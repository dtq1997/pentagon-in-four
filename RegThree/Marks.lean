module

public import RegThree.Layout

@[expose] public section

noncomputable section
/-! Pull the whole regular frame, and either ray of a corner, back to the model. -/
namespace RegThree
open Set Complex Filter Topology
open scoped ComplexConjugate

variable {n : ℕ} {x y d p : ℂ}

def adj (n : ℕ) (b : Bool) (x : ℂ) := x * (if b then root n else (root n)⁻¹)

def out (n : ℕ) (b : Bool) (x : ℂ) := adj n b x - x

@[simp] theorem out_true (n : ℕ) (x : ℂ) : out n true x = dir n x := by simp [out,adj,dir,mul_sub]

theorem previous_mem (hx : x ∈ crown n y) (hn : 0 < n) : x*(root n)⁻¹ ∈ crown n y := by
  change (x*(root n)⁻¹)^n = _
  rw [mul_pow,inv_pow,(root_primitive hn).pow_eq_one,inv_one,mul_one]; exact hx

theorem adj_mem (hx : x ∈ crown n y) (hn : 0 < n) (b : Bool) : adj n b x ∈ crown n y := by
  cases b
  · exact previous_mem hx hn
  · exact next_mem hx hn

theorem adj_ne (hn : 5 ≤ n) (hx : x ≠ 0) (b : Bool) : adj n b x ≠ x := by
  have h := (root_primitive (by omega : 0 < n)).ne_one (by omega)
  unfold adj; cases b <;> simp [hx,h]

theorem back_dir (hn : 0 < n) (x : ℂ) : out n false x = -dir n (x*(root n)⁻¹) := by
  simp [out,adj,dir,mul_sub,mul_assoc,inv_mul_cancel₀ ((root_primitive hn).ne_zero hn.ne')]

theorem conj_root (n : ℕ) : conj (root n) = (root n)⁻¹ := (inv_eq_conj (cis_norm _)).symm

structure Stance (g : Iso) where
  u : Circle
  rev : Bool
  act : ∀ z, g.symm z = g.symm 0 + u * (if rev then conj z else z)

namespace Layout
variable (L : Layout n) (i : Fin 3)

def stance : Stance (L.f i) :=
  let h := iso_form (L.f i).symm
  ⟨h.choose,h.choose_spec.choose,h.choose_spec.choose_spec⟩

def base : ℂ := (L.stance i).u

def radius (z : ℂ) := z-L.center i

def sense (b : Bool) : Bool := if (L.stance i).rev then !b else b

theorem base_norm : ‖L.base i‖ = 1 := Circle.norm_coe _

theorem base_ne : L.base i ≠ 0 := Circle.coe_ne_zero _

theorem sense_inj : Function.Injective (L.sense i) := by
  unfold sense; cases (L.stance i).rev <;> simp [Function.Injective]

theorem radius_pull (z : ℂ) : L.radius i ((L.f i).symm z) =
    L.base i * (if (L.stance i).rev then conj z else z) := by
  unfold radius center base; rw [(L.stance i).act z,add_sub_cancel_left]

theorem back_frame : (L.f i).symm '' frame n 1 = shift (L.center i) (frame n (L.base i)) := by
  have he : (L.f i).symm '' frame n 1 =
      shift (L.center i) (turn (L.stance i).u (reflect (L.stance i).rev (frame n 1))) := by
    have h := (L.stance i).act
    cases hrev : (L.stance i).rev <;> rw [hrev] at h <;>
      simp only [shift,turn,reflect,flip,image_image,Bool.false_eq_true,ite_true,ite_false] <;>
      exact congrArg (fun f => f '' frame n 1) (funext h)
  rw [he]; simp [reflect,turn_frame,base]

theorem sub_back : L.P ⊆ shift (L.center i) (frame n (L.base i)) := by
  rw [← L.back_frame]
  exact fun p hp => ⟨_,L.sub i ⟨p,hp,rfl⟩,(L.f i).symm_apply_apply _⟩

theorem radius_mem (hx : L.f i p ∈ crown n 1) : L.radius i p ∈ crown n (L.base i) := by
  have he : L.radius i p = _ := (congrArg (L.radius i) ((L.f i).symm_apply_apply p)).symm.trans
    (L.radius_pull i (L.f i p))
  change (L.radius i p)^n = _
  have h' : (L.f i p)^n = 1 := Eq.trans hx (one_pow _)
  rw [he,mul_pow]; split <;> simp [← map_pow,h']

def pullDir (L : Layout n) (i : Fin 3) (d : ℂ) :=
  L.base i * (if (L.stance i).rev then conj d else d)

theorem pull_add (L : Layout n) (i) (z d : ℂ) (a : ℝ) :
    (L.f i).symm (z + a • d) = (L.f i).symm z + a • L.pullDir i d := by
  rw [(L.stance i).act (z + _),(L.stance i).act z]
  unfold pullDir base
  cases (L.stance i).rev <;> simp [real_smul,mul_add,add_assoc,mul_left_comm]

theorem pull_out (L : Layout n) (i) (b : Bool) (x : ℂ) :
    L.pullDir i (out n b x) = out n (L.sense i b) (L.pullDir i x) := by
  unfold pullDir sense out adj
  cases (L.stance i).rev <;> cases b <;> simp [conj_root,mul_sub,mul_assoc]

theorem pull_adj (L : Layout n) (i) (b : Bool) (x : ℂ) :
    L.pullDir i (adj n b x) = adj n (L.sense i b) (L.pullDir i x) := by
  unfold pullDir sense adj
  cases (L.stance i).rev <;> cases b <;> simp [conj_root,mul_assoc]

theorem pull_ray (b : Bool) (z : ℂ) (a : ℝ) :
    (L.f i).symm (z + a • out n b z) = (L.f i).symm z + a •
      out n (L.sense i b) (L.radius i ((L.f i).symm z)) := by
  rw [L.pull_add,L.pull_out,L.radius_pull]; rfl

structure Contact (p : ℂ) : Prop where
  mem : p ∈ L.P
  corner : L.f i p ∈ crown n 1

theorem Contact.rad {L : Layout n} {i} (h : L.Contact i p) : L.radius i p ∈ crown n (L.base i) :=
  L.radius_mem i h.corner

theorem Contact.unit {L : Layout n} {i} (h : L.Contact i p) (hn : 0 < n) : ‖L.radius i p‖ = 1 :=
  crown_unit hn (L.base_norm i) h.rad

abbrev Corners (n : ℕ) := ↥(crown n 1)
abbrev Flag (n : ℕ) := Corners n × Bool

def pull (f : Flag n) := (L.f i).symm f.1.val

def Mark (f : Flag n) := L.Contact i (L.pull i f) ∧
  Ray L.P (L.pull i f) (out n (L.sense i f.2) (L.radius i (L.pull i f)))

include L in
theorem mark (hn : 0 < n) (f : Flag n) : ∃ i, L.Mark i f := by
  let z := f.1.val
  let d := out n f.2 z
  have hall : ∀ᶠ a : ℝ in 𝓝[>] 0, ∃ i, z + a • d ∈ L.part i := by
    have h0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    filter_upwards [eventually_mem_nhdsWithin,h0.eventually_lt_const zero_lt_one] with a ha ha'
    exact L.covered ((convex_convexHull ℝ _).add_smul_sub_mem (subset_convexHull ℝ _ f.1.property)
      (subset_convexHull ℝ _ (adj_mem f.1.property hn f.2)) ⟨(mem_Ioi.mp ha).le,ha'.le⟩)
  obtain ⟨j,hj⟩ := frequently_exists.mp hall.frequently
  have hz := (L.region j).closed.mem_of_frequently_of_tendsto hj (tend_line z d)
  obtain ⟨a,ha,ha'⟩ := (eventually_mem_nhdsWithin.and_frequently hj).exists
  have hback (x : ℂ) (hx : x ∈ L.part j) : (L.f j).symm x ∈ L.P := by
    obtain ⟨w,hw,rfl⟩ := hx; rwa [IsometryEquiv.symm_apply_apply]
  refine ⟨j,⟨hback _ hz,?_⟩,hback _ hz,a,ha,?_⟩
  · rw [pull,IsometryEquiv.apply_symm_apply]; exact f.1.property
  · have h := hback _ ha'; rw [L.pull_ray] at h; exact h
end Layout
end RegThree

/-! At a fixed point each handedness can occur at most once. -/
namespace RegThree
open Complex Set
variable {n : ℕ} {x y p d v : ℂ} {b : Bool} {V : Set ℂ}

def endpoint (n : ℕ) (b : Bool) (x : ℂ) := if b then x else x * root n

theorem side_wins (hn : 5 ≤ n) (hy : y ≠ 0) (hx : x ∈ crown n y) (b : Bool) :
    Wins b (frame n y) (endpoint n b x) (dir n x) := by
  have hd := dir_ne hn (crown_ne hx (by omega) hy)
  have he : height (dir n x) (endpoint n b x) = height (dir n x) x := by
    unfold endpoint; split; · rfl
    rw [← add_dir,map_add,height_self,add_zero]
  refine ⟨subset_convexHull ℝ _ ?_,fun z hz => he.trans_le (side_low hn hy hx z hz),fun z hz h => ?_⟩
  · unfold endpoint; split; · exact hx
    exact next_mem hx (by omega)
  · have h' := side_segment hn hy hx hz (h.trans he)
    rw [segment_eq_image',add_sub_cancel_left] at h'
    obtain ⟨a,ha,rfl⟩ := h'
    rw [map_add,map_smul,along_self hd,smul_eq_mul,mul_one]
    cases b <;> simp [endpoint,← add_dir,along_self hd,ha.1,ha.2]

def orient (b : Bool) (v : ℂ) := if b then v else -v

theorem orient_ne (hv : v ≠ 0) (b : Bool) : orient b v ≠ 0 := by cases b <;> simp [orient,hv]

def foot (n : ℕ) (b : Bool) (x : ℂ) := if b then x else x * (root n)⁻¹

theorem foot_mem (hn : 0 < n) (hx : x ∈ crown n y) (b : Bool) : foot n b x ∈ crown n y := by
  unfold foot; split; · exact hx
  exact previous_mem hx hn

theorem lane (hn : 0 < n) (b : Bool) (x : ℂ) :
    orient b (out n b x) = dir n (foot n b x) ∧ endpoint n b (foot n b x) = x ∧
    endpoint n (!b) (foot n b x) = adj n b x := by
  cases b <;> simp [orient,foot,endpoint,back_dir hn,adj,(root_primitive hn).ne_zero hn.ne']

theorem along_lane (hn : 5 ≤ n) (hy : y ≠ 0) (hx : x ∈ crown n y) (b : Bool) :
    Wins b (frame n y) x (orient b (out n b x)) := by
  obtain ⟨he,hf,_⟩ := lane (by omega : 0 < n) b x
  rw [he]; simpa only [hf] using side_wins hn hy (foot_mem (by omega) hx b) b

theorem Wins.no_back (hw : Wins b V p (orient b v)) (hv : v ≠ 0) : ¬ Ray V p (-v) := by
  rintro ⟨_,a,ha,h⟩
  have he : height (orient b v) (p+a • (-v)) = height (orient b v) p := by
    rw [map_add,map_smul,map_neg]; cases b <;> simp [orient]
  have ht := hw.tie _ h he
  rw [map_add,map_smul,map_neg,smul_eq_mul] at ht
  have e (z : ℂ) : along (-v) z = -along v z := by change (z/(-v)).re = _; rw [div_neg,neg_re]; rfl
  cases b <;> simp [orient,e,along_self hv,ha.not_ge] at ht

theorem Wins.no_down {d u : ℂ} (hw : Wins b V p d) (hu : 0 < height d u) : ¬ Ray V p (-u) := by
  rintro ⟨_,a,ha,h⟩
  have hh := hw.low _ h
  rw [map_add,map_smul,map_neg,smul_eq_mul,mul_neg,le_add_iff_nonneg_right,neg_nonneg] at hh
  exact (mul_pos ha hu).not_ge hh

theorem out_ne (hn : 5 ≤ n) (hx : x ≠ 0) (b : Bool) : out n b x ≠ 0 :=
  sub_ne_zero.mpr (adj_ne hn hx b)

theorem out_norm (hn : 0 < n) (hx : ‖x‖ = 1) (b : Bool) : ‖out n b x‖ = ‖root n - 1‖ := by
  cases b
  · rw [back_dir hn,norm_neg,dir,norm_mul,norm_mul,norm_inv,hx,root,cis_norm]; simp
  · rw [out_true,dir,norm_mul,hx,one_mul]

theorem out_inj (hn : 5 ≤ n) (b : Bool) : Function.Injective (out n b) := by
  have h : (if b then root n else (root n)⁻¹) - 1 ≠ 0 := by
    simpa [out,adj] using out_ne hn (one_ne_zero : (1:ℂ) ≠ 0) b
  intro x y e
  exact mul_right_cancel₀ h (show x*((if b then root n else (root n)⁻¹)-1) = y*_ by
    simpa only [out,adj,mul_sub,mul_one] using e)

theorem parallel_out (hn : 5 ≤ n) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h : ((out n b y)/(out n b x)).im = 0) : x = y ∨ y = -x := by
  let v := out n b y / out n b x
  have hd := out_ne hn (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)) b
  have hu : ‖v‖ = 1 := by
    unfold v; rw [norm_div,out_norm (by omega) hy,← out_norm (by omega) hx b,div_self (norm_ne_zero_iff.mpr hd)]
  have hv : (v.re:ℂ) = v := conj_eq_iff_re.mp (conj_eq_iff_im.mpr h)
  have he : |v.re| = 1 := by rw [← Real.norm_eq_abs,← norm_real,hv,hu]
  rcases eq_or_eq_neg_of_abs_eq he with h'|h'
  · have hv1 : v = 1 := by rw [← hv,h',ofReal_one]
    exact .inl ((out_inj hn b) ((div_eq_one_iff_eq hd).mp hv1).symm)
  · have hv1 : v = -1 := by rw [← hv,h',ofReal_neg,ofReal_one]
    right; apply out_inj hn b
    rw [(div_eq_iff hd).mp hv1,neg_one_mul]; unfold out adj; rw [neg_mul,neg_sub_neg,neg_sub]

namespace Layout
variable {L : Layout n} {i j : Fin 3}

theorem radius_in (h : p ∈ L.P) (i : Fin 3) : L.radius i p ∈ frame n (L.base i) := by
  obtain ⟨w,hw,rfl⟩ := L.sub_back i h
  rwa [radius,add_sub_cancel_left]

theorem Contact.restrict (h : L.Contact i p) (hw : Wins b (frame n (L.base i)) (L.radius i p) d) :
    Wins b L.P p d := by
  have he : L.center i + L.radius i p = p := add_sub_cancel ..
  simpa only [he] using hw.shifted (L.center i) (L.sub_back i) (he.symm ▸ h.mem : L.center i + L.radius i p ∈ L.P)

private theorem Contact.wins (h : L.Contact i p) (hn : 5 ≤ n) (b : Bool) :
    Wins b L.P p (orient b (out n b (L.radius i p))) :=
  h.restrict (along_lane hn (L.base_ne i) h.rad b)

private theorem side_sign (hw : Wins b L.P p (orient b v)) (hr : Ray L.P p d) :
    if b then 0 ≤ (d/v).im else (d/v).im ≤ 0 := by
  have hh : 0 ≤ height (orient b v) d := by
    by_contra! he
    exact hw.no_down (show 0 < height (orient b v) (-d) by rwa [map_neg,neg_pos]) (by rwa [neg_neg])
  change if b then 0 ≤ height v d else height v d ≤ 0
  cases b <;> simpa only [orient,Bool.false_eq_true,ite_false,ite_true,height_neg,neg_nonneg] using hh

theorem mark_unique (hn : 5 ≤ n) (hs : L.Separate) (hi : L.Contact i p) (hj : L.Contact j p)
    (h1 : Ray L.P p (out n b (L.radius i p))) (h2 : Ray L.P p (out n b (L.radius j p))) : i = j := by
  have ha := side_sign (hi.wins hn b) h2
  have hb := side_sign (hj.wins hn b) h1
  have he : (out n b (L.radius j p)/out n b (L.radius i p)).im = 0 := by
    cases b
    · refine le_antisymm ha (le_of_not_gt fun h => ?_)
      rw [← inv_div,inv_im] at h
      simp only [Bool.false_eq_true,ite_false] at hb
      exact (div_nonneg (neg_nonneg.mpr hb) (normSq_nonneg _)).not_gt h
    · exact le_antisymm (le_of_not_gt fun h => (swap_div h).not_ge hb) ha
  rcases parallel_out hn (hi.unit (by omega)) (hj.unit (by omega)) he with he|he
  · apply hs i j p hi.mem _ hi.corner hj.corner
    simpa only [radius,sub_right_inj] using he
  · have hd := out_ne hn (crown_ne hi.rad (by omega) (L.base_ne i)) b
    rw [he,show out n b (-L.radius i p) = -out n b (L.radius i p) by
      unfold out adj; rw [neg_mul,neg_sub_neg,neg_sub]] at h2
    exact ((hi.wins hn b).no_back hd h2).elim
end Layout
end RegThree
