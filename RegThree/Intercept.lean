module

public import RegThree.Support
public import RegThree.Bend
public import RegThree.Missing

@[expose] public section

noncomputable section
/-! Coordinates on either traversal of a supporting side. -/
namespace RegThree
open Set Complex
variable {n : ℕ} {b : Bool} {x y v z p : ℂ} {V : Set ℂ} {a t : ℝ}

theorem lane_line (b : Bool) (x v : ℂ) (a : ℝ) :
    height (orient b v) (x+a • v) = height (orient b v) x := by
  cases b <;> simp only [orient,Bool.false_eq_true,ite_false,ite_true,height_neg,height_line]

theorem Wins.before (h : Wins b V (p+a • v) (orient b v)) (hv : v ≠ 0) (ht : p+t • v ∈ V) : a ≤ t := by
  by_contra! hh
  apply h.no_back hv
  refine ⟨h.mem,a-t,sub_pos.mpr hh,?_⟩
  rw [smul_neg,sub_smul,neg_sub,add_assoc,add_sub_cancel]; exact ht

theorem lane_point (hn : 5 ≤ n) (hy : y ≠ 0) (hx : x ∈ crown n y) (hz : z ∈ frame n y)
    (he : height (orient b (out n b x)) z = height (orient b (out n b x)) x) :
    ∃ a ∈ Icc (0:ℝ) 1, z = x + a • out n b x := by
  obtain ⟨h1,h2,h3⟩ := lane (by omega : 0 < n) b x
  rw [h1] at he
  have hp := foot_mem (by omega : 0 < n) hx b
  have ht := side_wins hn hy hp b
  have he' : height (dir n (foot n b x)) z = height (dir n (foot n b x)) (foot n b x) := by
    rw [he]
    rw [h2] at ht
    exact le_antisymm (ht.low _ (subset_convexHull ℝ _ hp)) (side_low hn hy hp _ ht.mem)
  have hseg := side_segment hn hy hp hz he'
  rw [add_dir] at hseg
  have h : z ∈ segment ℝ x (adj n b x) := by
    rw [← h3]; nth_rw 1 [← h2]
    cases b
    · rw [segment_symm]; exact hseg
    · exact hseg
  rw [segment_eq_image'] at h
  obtain ⟨a,ha,ha'⟩ := h
  exact ⟨a,ha,ha'.symm⟩

theorem lane_clear (hn : 5 ≤ n) (hy : ‖y‖ = 1) (hb : Body (frame n y)) (hx : x ∈ crown n y)
    (b : Bool) (ht : t ∈ Ioo (0:ℝ) 1) :
    tip (frame n y) (x+t • out n b x) (adj n b (out n b x)) = 0 := by
  have hp : 0 < n := by omega
  have hy' := norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)
  have hd := out_ne hn (crown_ne hx hp hy') b
  have h1 : x+t • out n b x ≠ x := by simpa using smul_ne_zero ht.1.ne' hd
  have h2 : x+t • out n b x ≠ adj n b x := by
    intro h
    apply ht.2.ne
    apply smul_left_injective ℝ hd
    simpa only [one_smul,out] using (eq_sub_of_add_eq' h)
  by_contra h
  have hz := (tip_incident hn hy hb ((adj_norm ..).trans (out_norm hp (crown_unit hp hy hx) b)) h).1
  have he := lane_line b x (out n b x) t
  rw [(lane hp b x).1] at he
  have ha := side_low hn hy' (foot_mem hp hx b) _ (subset_convexHull ℝ _ hx)
  have hw := along_lane hn hy' hx b
  rw [(lane hp b x).1] at hw
  have hl := hw.low _ (subset_convexHull ℝ _ (foot_mem hp hx b))
  have hh := he.trans (le_antisymm hl ha)
  cases b
  · have hh' : foot n false x * root n = x := (lane hp false x).2.1
    exact (crown_high hn hy' (foot_mem hp hx false) hz h2 (by rwa [hh'])).ne hh.symm
  · exact (crown_high hn hy' (foot_mem hp hx true) hz h1 h2).ne hh.symm
end RegThree

/-! A record is an endpoint strictly along an outer side, measured from
its owner's corner. We count only the direction obtained by one more turn. -/
namespace RegThree
open Set Complex
variable {n : ℕ} {L : Layout n} {i : Fin 3} {x p : ℂ} {b : Bool} {t : ℝ}

def trail (n : ℕ) (P : Set ℂ) (p x : ℂ) (b : Bool) (t : ℝ) :=
  tip P (p + t • out n b x) (adj n b (out n b x)) ≠ 0

namespace Layout

def records (L : Layout n) := {t : ℝ | t ∈ Ioo (0:ℝ) 1 ∧
  ∃ i x b, x ∈ crown n 1 ∧ x ∈ L.part i ∧ trail n (L.part i) x x b t}

theorem finite_records (L : Layout n) (hn : 5 ≤ n) : L.records.Finite := by
  have hf (i : Fin 3) (x) (hx : x ∈ crown n 1) (b : Bool) : {t | trail n (L.part i) x x b t}.Finite := by
    have hd := out_ne hn (crown_ne hx (by omega) one_ne_zero) b
    have h := (L.region i).finite_tip (adj_ne_zero (by omega : 0 < n) hd b)
    exact h.preimage (show InjOn (fun t : ℝ => x+t • out n b x) _ from
      (show Function.Injective (fun t : ℝ => x+t • out n b x) from
        fun _ _ he => smul_left_injective ℝ hd (add_left_cancel he)).injOn)
  apply (finite_iUnion fun i => (crown_finite (by omega : 0 < n)).biUnion fun x hx =>
    finite_iUnion (hf i x hx)).subset
  rintro t ⟨_,i,x,b,hx,_,ht⟩
  exact mem_iUnion.mpr ⟨i,mem_iUnion₂.mpr ⟨x,hx,mem_iUnion.mpr ⟨b,ht⟩⟩⟩

theorem pull_trail (L : Layout n) (i x b t) : trail n (L.part i) x x b t ↔
    trail n L.P ((L.f i).symm x) (L.radius i ((L.f i).symm x)) (L.sense i b) t := by
  rw [trail,trail,L.pull_tip,L.pull_ray,L.pull_adj,L.pull_out,L.radius_pull]
  rfl

theorem Contact.record (hc : L.Contact i p) (ht : t ∈ Ioo (0:ℝ) 1)
    (h : trail n L.P p (L.radius i p) b t) : t ∈ L.records := by
  obtain ⟨c,hc'⟩ := Finite.surjective_of_injective (L.sense_inj i) b
  refine ⟨ht,i,_,c,hc.corner,⟨_,hc.mem,rfl⟩,?_⟩
  rwa [L.pull_trail,hc',IsometryEquiv.symm_apply_apply]

theorem Contact.clear (hc : L.Contact i p) (hn : 5 ≤ n) (hs : L.Separate) (hx : ‖x‖ = 1)
    (hw : Wins b L.P p (orient b (out n b x))) :
    RegThree.tip L.P p (adj n b (out n b x)) = 0 := by
  have hp : 0 < n := by omega
  have hv := out_ne hn (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)) b
  rw [hc.tip hn hs (adj_ne_zero hp hv b)]
  by_contra h
  obtain ⟨_,c,he⟩ := tip_incident hn (L.base_norm i) (frame_body hp L.full (L.stance i).u)
    ((adj_norm ..).trans (out_norm hp hx b)) h
  exact no_bend hn hv hw (hc.ray hn hs) c he
end Layout
end RegThree

/-! The first record, and the strictly shorter one forced by cancellation. -/
namespace RegThree.Layout
open Set Complex
variable {n : ℕ} {L : Layout n} {i : Fin 3} {p q x v : ℂ} {b c : Bool} {t a : ℝ}

private theorem coordinate (hn : 5 ≤ n) (hx : L.radius i p ∈ crown n (L.base i))
    (hw : Wins c L.P q (orient b (out n b (L.radius i p)))) (ht : p + t • out n b (L.radius i p) ∈ L.P) :
    ∃ a ∈ Icc (0:ℝ) 1, q = p + a • out n b (L.radius i p) := by
  have hl := along_lane hn (L.base_ne i) hx b
  have h1 := hl.low _ (radius_in (L := L) hw.mem i)
  have h2 := hw.low _ ht
  rw [lane_line] at h2
  have he := h1.eq_of_not_lt (by simp only [radius,map_sub,sub_lt_sub_iff_right]; exact h2.not_gt) |>.symm
  obtain ⟨a,ha,hq⟩ := lane_point hn (L.base_ne i) hx (radius_in (L := L) hw.mem i) he
  exact ⟨a,ha,sub_left_inj.mp (hq.trans (add_sub_right_comm ..).symm)⟩

private theorem face_at (hw : Wins c L.P (p+a • v) (orient b v)) (ht : p+t • v ∈ L.P)
    (hne : p+t • v ≠ p+a • v) : Face L.P (p+a • v) (orient b v) :=
  ⟨hw.mem,hw.low,_,ht,hne,(lane_line ..).trans (lane_line ..).symm⟩

theorem initial (hn : 5 ≤ n) (hs : L.Separate) : L.records.Nonempty := by
  obtain ⟨i,p,hp,hmiss⟩ := short_start hn hs
  have hv := out_ne hn (crown_ne hp.rad (by omega) (L.base_ne i)) true
  obtain ⟨q,j,hw,hq⟩ := contact_winner hn hs (orient_ne hv true) false
  have ht : p + (0:ℝ) • out n true (L.radius i p) ∈ L.P := by simpa using hp.mem
  obtain ⟨a,ha,rfl⟩ := coordinate hn hp.rad hw ht
  have hlt : a < 1 := ha.2.lt_of_ne fun h => hmiss (by simpa [h] using hq.mem)
  have hne : p ≠ p + a • out n true (L.radius i p) := by
    intro he
    have h := hw
    rw [← he] at h
    have h' : Wins false L.P p (orient false (-out n true (L.radius i p))) := by simpa [orient] using h
    exact h'.no_back (neg_ne_zero.mpr hv) (by simpa using hp.ray hn hs true)
  have hf := face_at hw ht (by simpa only [zero_smul,add_zero] using hne)
  have he : L.radius j (p + a • out n true (L.radius i p)) = L.radius i p * root n := by
    rw [(lane (by omega : 0 < n) true _).1] at hw hf
    exact hq.align hn hs (hp.unit (by omega)) hw hf
  have hd := adj_ne_zero (by omega : 0 < n) hv true
  refine ⟨a,hp.record ⟨ha.1.lt_of_ne fun h => hne (by rw [← h,zero_smul,add_zero]),hlt⟩ (b := true) ?_⟩
  rw [trail,hq.tip hn hs hd,adj_out,show adj n true (L.radius i p) = _ from he.symm,out_true n (L.radius j _)]
  exact tip_start hn (L.base_norm j) (frame_body (by omega) L.full (L.stance j).u) hq.rad

theorem restart (hn : 5 ≤ n) (hs : L.Separate) (hx : L.radius i p ∈ crown n (L.base i))
    (hp : p ∉ L.P) (ht : t ∈ Ioo (0:ℝ) 1) (h : trail n L.P p (L.radius i p) b t) :
    ∃ s ∈ L.records, s < t := by
  have hpos : 0 < n := by omega
  have hu := crown_unit hpos (L.base_norm i) hx
  have hv := out_ne hn (crown_ne hx hpos (L.base_ne i)) b
  obtain ⟨q,j,hw,hq⟩ := contact_winner hn hs (orient_ne hv b) b
  have hm := tip_mem L.shape.closed h
  obtain ⟨a,ha,rfl⟩ := coordinate hn hx hw hm
  have h0 : 0 < a := ha.1.lt_of_ne fun e => hp (by simpa [← e] using hq.mem)
  have hne : p+t • out n b (L.radius i p) ≠ p+a • out n b (L.radius i p) := by
    intro he; apply h; rw [he]; exact hq.clear hn hs hu hw
  have hlt := (hw.before hv hm).lt_of_ne (fun e => hne (by rw [e]))
  have hf := face_at hw hm hne
  obtain ⟨h1,h2,_⟩ := lane hpos b (L.radius i p)
  rw [h1] at hw hf
  have he := (hq.align hn hs (crown_unit hpos (L.base_norm i) (foot_mem hpos hx b)) hw hf).trans h2
  refine ⟨t-a,hq.record ⟨sub_pos.mpr hlt,(sub_lt_self _ h0).trans ht.2⟩ (b := b) ?_,sub_lt_self _ h0⟩
  rwa [trail,he,add_assoc,← add_smul,add_sub_cancel]
end RegThree.Layout

/-! Cancellation at a least intercept would force a smaller one. -/
namespace RegThree.Layout
open Set

theorem force (n : ℕ) (hn : 5 ≤ n) (L : Layout n) : ¬L.Separate := by
  intro hs
  obtain ⟨t,⟨ht,i,x,b,hx,hi,h⟩,hmin⟩ :=
    exists_min_image _ id (L.finite_records hn) (initial hn hs)
  have hp : 0 < n := by omega
  have hd := adj_ne_zero hp (out_ne hn (crown_ne hx hp one_ne_zero) b) b
  have hb : Body (frame n 1) := frame_body hp L.full 1
  obtain ⟨j,hj,hj'⟩ := cancel hd h (lane_clear hn (norm_one (α := ℂ)) hb hx b ht)
  have hm : (L.f j).symm x ∉ L.P := by
    intro he
    exact hj (owner hn hs hx ⟨_,he,IsometryEquiv.apply_symm_apply ..⟩ hi)
  have hc := L.radius_mem j (p := (L.f j).symm x) (by rwa [IsometryEquiv.apply_symm_apply])
  obtain ⟨s,hs',hlt⟩ := restart hn hs hc hm ht ((L.pull_trail j x b t).mp hj')
  exact hlt.not_ge (hmin s hs')
end RegThree.Layout
