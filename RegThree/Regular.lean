module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import RegThree.Face

@[expose] public section

noncomputable section
/-! The vertices to the left of a regular side. -/
namespace RegThree
open Set Complex

def step (n : ℕ) : ℝ := 2 * Real.pi / n

def cis (a : ℝ) := exp (a*I)

def root (n : ℕ) := cis (step n)

def crown (n : ℕ) (y : ℂ) := {z : ℂ | z^n = y^n}

def frame (n : ℕ) (y : ℂ) := convexHull ℝ (crown n y)

variable {n : ℕ} {x y z : ℂ}

theorem step_bounds (hn : 5 ≤ n) : 0 < step n ∧ step n < Real.pi/2 := by
  have hn' : (4:ℝ) < n := by exact_mod_cast (show 4 < n by omega)
  have h : 0 < (n:ℝ) := lt_trans (by norm_num) hn'
  refine ⟨div_pos (mul_pos zero_lt_two Real.pi_pos) h,?_⟩
  rw [step,div_lt_div_iff₀ h zero_lt_two,mul_right_comm]
  exact (show 2*2*Real.pi = Real.pi*4 by ring).trans_lt (mul_lt_mul_of_pos_left hn' Real.pi_pos)

@[simp] theorem cis_norm (a : ℝ) : ‖cis a‖ = 1 := norm_exp_ofReal_mul_I _

theorem cis_add (a b : ℝ) : cis (a+b) = cis a * cis b := by
  rw [cis,cis,cis,ofReal_add,add_mul,exp_add]

theorem cis_sub (a b : ℝ) : cis (a-b) = cis a / cis b := by
  rw [cis,cis,cis,ofReal_sub,sub_mul,exp_sub]

theorem root_primitive (hn : 0 < n) : IsPrimitiveRoot (root n) n := by
  rw [root,cis,step]; push_cast
  rw [div_mul_eq_mul_div]; exact isPrimitiveRoot_exp n hn.ne'

theorem root_pow (n k : ℕ) : root n ^ k = cis (k * step n) := by
  rw [root,cis,cis,ofReal_mul,ofReal_natCast,mul_assoc,exp_natCast_mul]

theorem root_pow_n (hn : 0 < n) (k : ℕ) : (root n ^ k)^n = 1 := by
  rw [← pow_mul,mul_comm,pow_mul,(root_primitive hn).pow_eq_one,one_pow]

theorem crown_finite (hn : 0 < n) : (crown n 1).Finite := by
  let : NeZero n := ⟨hn.ne'⟩
  apply (finite_range (fun i : Fin n => root n ^ i.val)).subset
  intro w hw
  obtain ⟨k,hk,he⟩ := (root_primitive hn).eq_pow_of_pow_eq_one
    (show w^n = 1 from (show w^n = 1^n from hw).trans (one_pow _))
  exact ⟨⟨k,hk⟩,he⟩

private theorem half_chord (a : ℝ) : cis a - 1 = (2*I) * (Real.sin (a/2) : ℂ) * cis (a/2) := by
  have h : (Real.sin (a/2) : ℂ) = (cis (a/2) - cis (-(a/2))) / (2*I) := by
    rw [ofReal_sin,Complex.sin, cis,cis,ofReal_neg,neg_mul]; field_simp; ring_nf; rw [I_sq]; ring
  rw [h,mul_div_cancel₀ _ (mul_ne_zero two_ne_zero I_ne_zero),sub_mul,← cis_add,← cis_add,
    add_halves,neg_add_cancel]; simp [cis]

theorem higher (hn : 5 ≤ n) (hz : z^n = 1) (hz0 : z ≠ 1) (hz1 : z ≠ root n) :
    0 < ((z-1)/(root n-1)).im := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨k,hk,rfl⟩ := (root_primitive (by omega : 0 < n)).eq_pow_of_pow_eq_one hz
  have hk' : 1 < k := by
    by_contra! hk'
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk' with h|h
    · exact hz0 (by rw [h,pow_zero])
    · exact hz1 (by rw [h,pow_one])
  have hs := (step_bounds hn).1
  have hl : step n < (k:ℝ)*step n := lt_mul_of_one_lt_left hs (by exact_mod_cast hk')
  have hu : (k:ℝ)*step n < 2*Real.pi := by
    have he : (n:ℝ)*step n = 2*Real.pi := mul_div_cancel₀ _ (by exact_mod_cast (show n ≠ 0 by omega))
    exact (mul_lt_mul_of_pos_right (by exact_mod_cast hk) hs).trans_eq he
  rw [root_pow,root,half_chord,half_chord,mul_div_mul_comm,
    mul_div_mul_left _ _ (mul_ne_zero two_ne_zero I_ne_zero),← cis_sub,← ofReal_div,
    mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,cis,exp_ofReal_mul_I_im]
  exact mul_pos (div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)))
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

theorem crown_ne (hx : x ∈ crown n y) (hn : 0 < n) (hy : y ≠ 0) : x ≠ 0 :=
  fun h => pow_ne_zero n hy (hx.symm.trans (by rw [h,zero_pow hn.ne']))

theorem next_mem (hx : x ∈ crown n y) (hn : 0 < n) : x*root n ∈ crown n y := by
  change (x*root n)^n = y^n
  rw [mul_pow,(root_primitive hn).pow_eq_one,mul_one]; exact hx

theorem crown_high (hn : 5 ≤ n) (hy : y ≠ 0) (hx : x ∈ crown n y) (hz : z ∈ crown n y)
    (h1 : z ≠ x) (h2 : z ≠ x*root n) :
    height (x*(root n-1)) x < height (x*(root n-1)) z := by
  have hx' := crown_ne hx (by omega) hy
  have hh := higher hn (z := z/x) (by rw [div_pow,show z^n = x^n from Eq.trans hz (Eq.symm hx),
      div_self (pow_ne_zero _ hx')]) (mt (div_eq_one_iff_eq hx').mp h1)
      (mt (div_eq_iff_mul_eq hx').mp (by rw [mul_comm (root n) x]; exact h2.symm))
  rw [← sub_pos,← map_sub]
  change 0 < ((z-x)/(x*(root n-1))).im
  rwa [div_mul_eq_div_div,sub_div,div_self hx']
end RegThree

/-! The two endpoints on the supporting line with the region on its left. -/
namespace RegThree
open Set Complex

def Low (C : Set ℂ) (z d : ℂ) := ∀ w ∈ C, height d z ≤ height d w

def bottom (C : Set ℂ) (z d : ℂ) : ℤ :=
  bit (Ray C z (-d) ∧ Low C z d) - bit (Ray C z d ∧ Low C z d)

variable {C : Set ℂ} {z d a : ℂ}

private theorem jump_body (hc : Body C) (z : ℂ) (hd : d ≠ 0) :
    jump C z d = bit (Ray C z d ∧ Low C z d) - bit (Ray C z d ∧ Low C z (-d)) := by
  have hl : Side C z d (d*I) ↔ ¬ Low C z (-d) := by
    rw [left_side hd]; simp [Low]
  have hr : Side C z d (-(d*I)) ↔ ¬ Low C z d := by
    rw [right_side hd]; simp [Low]
  rw [jump,touch_iff hc (left_ne hd),touch_iff hc (right_ne hd),hl,hr]
  have hb (p q : Prop) : bit (p ∧ ¬q) = bit p - bit (p ∧ q) := by
    by_cases hp : p <;> by_cases hq : q <;> simp [bit,hp,hq]
  rw [hb,hb]; abel

theorem tip_body (hc : Body C) (z : ℂ) (hd : d ≠ 0) :
    tip C z d = bottom C z d + bottom C z (-d) := by
  rw [tip,jump_body hc _ hd,jump_body hc _ (neg_ne_zero.mpr hd),bottom,bottom,neg_neg]; abel

theorem bottom_face (hd : d ≠ 0) (h : bottom C z d ≠ 0) : Face C z d := by
  by_cases h1 : Ray C z d ∧ Low C z d
  · exact ⟨h1.1.1,h1.2,h1.1.other hd⟩
  have h2 : Ray C z (-d) ∧ Low C z d := by
    by_contra h2; exact h (by rw [bottom,bit_false h1,bit_false h2,sub_self])
  obtain ⟨x,hx,hxz,he⟩ := h2.1.other (neg_ne_zero.mpr hd)
  exact ⟨h2.1.1,h2.2,x,hx,hxz,by simpa using he⟩

private theorem end_test (hd : d ≠ 0) (ha : a ∈ C) (hl : Low C a d) (hb : a+d ∈ C)
    (he : ∀ w ∈ C, height d w = height d a → w ∈ segment ℝ a (a+d))
    (hz : z ∈ C) (h : height d z = height d a) :
    bottom C z d = bit (z = a+d) - bit (z = a) := by
  have low : Low C z d := fun w hw => h.trans_le (hl w hw)
  have hseg (w) (hw : w ∈ C) (h' : height d w = height d a) :
      ∃ t ∈ Icc (0:ℝ) 1, a + t • d = w := by
    simpa only [segment_eq_image',add_sub_cancel_left,mem_image] using he w hw h'
  obtain ⟨t,ht,rfl⟩ := hseg _ hz h
  have inj : Function.Injective (fun u : ℝ => a + u • d) := fun _ _ h =>
    smul_left_injective ℝ hd (add_left_cancel h)
  have bounded (u : ℝ) (hu : a + u • d ∈ C) : u ∈ Icc (0:ℝ) 1 := by
    obtain ⟨v,hv,he⟩ := hseg _ hu (height_line ..)
    exact inj he ▸ hv
  have hf : Ray C (a+t • d) d ↔ a+t • d ≠ a+d := by
    constructor
    · rintro ⟨_,u,hu,hw⟩ he
      have ht' : t = 1 := inj (by simpa using he)
      rw [add_assoc,← add_smul] at hw
      exact (not_le.mpr (by linarith : 1 < t+u)) (bounded _ hw).2
    · intro hn
      have hl : t < 1 := ht.2.lt_of_ne fun h => hn (by rw [h,one_smul])
      exact ⟨hz,1-t,sub_pos.mpr hl,by rw [add_assoc,← add_smul,add_sub_cancel,one_smul]; exact hb⟩
  have hr : Ray C (a+t • d) (-d) ↔ a+t • d ≠ a := by
    constructor
    · rintro ⟨_,u,hu,hw⟩ he
      have ht' : t = 0 := inj (by simpa using he)
      rw [smul_neg,add_assoc,← sub_eq_add_neg,← sub_smul] at hw
      exact (not_le.mpr (by linarith : t-u < 0)) (bounded _ hw).1
    · intro hn
      have hl : 0 < t := ht.1.lt_of_ne fun h => hn (by rw [← h,zero_smul,add_zero])
      exact ⟨hz,t,hl,by rw [smul_neg,add_neg_cancel_right]; exact ha⟩
  have bit_ne (x y : ℂ) : bit (x ≠ y) = 1 - bit (x = y) := by
    by_cases h : x = y <;> simp [bit,h]
  rw [bottom,and_iff_left low,and_iff_left low,hf,hr,bit_ne,bit_ne]; abel

theorem bottom_segment (hd : d ≠ 0) (ha : a ∈ C) (hl : Low C a d) (hb : a+d ∈ C)
    (he : ∀ w ∈ C, height d w = height d a → w ∈ segment ℝ a (a+d)) (z : ℂ) :
    bottom C z d = bit (z = a+d) - bit (z = a) := by
  by_cases h : z ∈ C ∧ height d z = height d a
  · exact end_test hd ha hl hb he h.1 h.2
  have hn : bottom C z d = 0 := by
    by_contra h'
    have f := bottom_face hd h'
    exact h ⟨f.mem,le_antisymm (f.low _ ha) (hl _ f.mem)⟩
  have h1 : z ≠ a := by rintro rfl; exact h ⟨ha,rfl⟩
  have h2 : z ≠ a+d := by rintro rfl; exact h ⟨hb,by rw [map_add,height_self,add_zero]⟩
  rw [hn,bit_false h1,bit_false h2,sub_self]
end RegThree

/-! The outward-facing orientation determines a regular side uniquely. -/
namespace RegThree
open Set Complex
variable {n : ℕ} {a x y z d : ℂ}

def dir (n : ℕ) (x : ℂ) := x*(root n-1)

theorem dir_ne (hn : 5 ≤ n) (hx : x ≠ 0) : dir n x ≠ 0 :=
  mul_ne_zero hx (sub_ne_zero.mpr ((root_primitive (by omega : 0 < n)).ne_one (by omega)))

@[simp] theorem add_dir (x : ℂ) (n : ℕ) : x + dir n x = x*root n := by rw [dir,mul_sub,mul_one,add_sub_cancel]

theorem side_low (hn : 5 ≤ n) (hy : y ≠ 0) (hx : x ∈ crown n y) :
    Low (frame n y) x (dir n x) := by
  have h : crown n y ⊆ {w | height (dir n x) x ≤ height (dir n x) w} := by
    intro w hw
    change height (dir n x) x ≤ height (dir n x) w
    by_cases h1 : w = x
    · exact le_of_eq (congrArg _ h1.symm)
    by_cases h2 : w = x*root n
    · rw [h2,← add_dir,map_add,height_self,add_zero]
    exact (crown_high hn hy hx hw h1 h2).le
  exact fun _ hz => convexHull_min h (convex_halfSpace_ge (height _).isLinear _) hz

theorem side_segment (hn : 5 ≤ n) (hy : y ≠ 0) (hx : x ∈ crown n y)
    (hz : z ∈ frame n y) (he : height (dir n x) z = height (dir n x) x) :
    z ∈ segment ℝ x (x + dir n x) := by
  have hv := fun w hw => side_low hn hy hx w (subset_convexHull ℝ _ hw)
  rw [add_dir,← convexHull_pair]
  apply convexHull_mono _ (cut_hull hv hz he)
  rintro w ⟨hw,h⟩
  by_contra hh
  simp only [mem_insert_iff,mem_singleton_iff,not_or] at hh
  exact (crown_high hn hy hx hw hh.1 hh.2).ne h.symm

theorem swap_div {u v : ℂ} (h : 0 < (v/u).im) : (u/v).im < 0 := by
  have hn : v/u ≠ 0 := fun e => by simp [e] at h
  rw [← inv_div,inv_im]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr h) (normSq_pos.mpr hn)

private theorem along (hn : 5 ≤ n) (hy : y ≠ 0) (hx : x ∈ crown n y) (hz : z ∈ crown n y)
    (hl : Low (frame n y) x d) (hne : z ≠ x) {u : ℝ} (hu : 0 < u) (he : z = x + u • d) :
    dir n x = u • d := by
  have e : z = x*root n := by
    by_contra h
    have hh := crown_high hn hy hx hz hne h
    rw [← sub_pos,← map_sub,he,add_sub_cancel_left,map_smul,smul_eq_mul] at hh
    have h' : (dir n x/d).im < 0 := swap_div (pos_of_mul_pos_right hh hu.le)
    have h'' := hl _ (subset_convexHull ℝ _ (next_mem hx (by omega)))
    rw [← add_dir,map_add,le_add_iff_nonneg_right] at h''
    exact h'.not_ge h''
  rw [← add_dir] at e
  exact add_left_cancel (e.symm.trans he)

theorem Face.align (hn : 5 ≤ n) (hy : y ≠ 0) (hd : d ≠ 0) (h : Face (frame n y) z d) :
    ∃ x ∈ crown n y, ∃ u : ℝ, 0 < u ∧ dir n x = u • d := by
  obtain ⟨x,hx,w,hw,hne,he,hf⟩ := h.vertices
  have lo {v} (hv : height d v = height d z) : Low (frame n y) v d := fun p hp => hv.trans_le (h.low p hp)
  obtain ⟨u,hu⟩ := (height_eq hd).mp (hf.trans he.symm)
  rcases lt_trichotomy u 0 with hl|hl|hl
  · refine ⟨w,hw,-u,neg_pos.mpr hl,along hn hy hw hx (lo hf) hne (neg_pos.mpr hl) ?_⟩
    simp [hu]
  · exact (hne (by simpa [hl] using hu.symm)).elim
  · exact ⟨x,hx,u,hl,along hn hy hx hw (lo he) hne.symm hl hu⟩

theorem Face.match_unit (hn : 5 ≤ n) (hy : ‖y‖ = 1) (ha : ‖a‖ = 1)
    (h : Face (frame n y) z (dir n a)) : a ∈ crown n y := by
  have ha' : a ≠ 0 := norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)
  obtain ⟨x,hx,u,hu,he⟩ := h.align hn (norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)) (dir_ne hn ha')
  have h' : x = u • a := by
    rw [dir,dir,← smul_mul_assoc] at he
    exact mul_right_cancel₀ (sub_ne_zero.mpr ((root_primitive (by omega : 0 < n)).ne_one (by omega))) he
  have hnorm : ‖x/y‖ = 1 := norm_eq_one_of_pow_eq_one (n := n) (by
    rw [div_pow,show x^n = y^n from hx,div_self (pow_ne_zero _ (norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)))]) (by omega)
  rw [norm_div,hy,div_one,h',norm_smul,Real.norm_eq_abs,abs_of_pos hu,ha,mul_one] at hnorm
  rwa [h',hnorm,one_smul] at hx

open Classical in

theorem frame_bottom (hn : 5 ≤ n) (hy : ‖y‖ = 1) (ha : ‖a‖ = 1) (z : ℂ) :
    bottom (frame n y) z (dir n a) =
      if a^n = y^n then bit (z = a*root n) - bit (z = a) else 0 := by
  have hy' := norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)
  have hd := dir_ne hn (norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero))
  split_ifs with h
  · change a ∈ crown n y at h
    rw [← add_dir]
    exact bottom_segment hd (subset_convexHull ℝ _ h) (side_low hn hy' h)
      (by rw [add_dir]; exact subset_convexHull ℝ _ (next_mem h (by omega)))
      (fun _ => side_segment hn hy' h) z
  · by_contra h'
    exact h ((bottom_face hd h').match_unit hn hy ha)
end RegThree
