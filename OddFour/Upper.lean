module

public import OddFour.Sectors
public import OddFour.Slices

@[expose] public section

/-! Replace the rectangle and reflection steps of `finite.md` lines 102–109
by one translation pairing per half-sector. The two vertices of the edge
supply the required quarter shifts in both orientations. -/
noncomputable section
open Complex Filter Finset
open scoped ComplexConjugate
namespace OddFour
variable {n M : ℕ} {a z : ℂ}

def X (n : ℕ) (z : ℂ) := -z.re / Real.cos (alpha n)
def Y (n : ℕ) (z : ℂ) := z.im / Real.sin (alpha n)

theorem Form.X {f : ℂ → ℂ} (hf : Flat f) : Form (fun z => OddFour.X n (f z)) := by
  simpa only [OddFour.X,neg_div,div_eq_mul_inv,neg_mul,mul_neg,mul_comm] using
    hf.1.scale (-(Real.cos (alpha n))⁻¹)

theorem Form.Y {f : ℂ → ℂ} (hf : Flat f) : Form (fun z => OddFour.Y n (f z)) := by
  simpa only [OddFour.Y,div_eq_mul_inv,mul_comm] using hf.2.scale (Real.sin (alpha n))⁻¹

theorem Form.negate {f : ℂ → ℝ} (h : Form f) : Form (fun z => -f z) := by
  simpa only [neg_one_mul] using h.scale (-1)

theorem leg_iff (hn : 5 ≤ n) : leg (X n z) (Y n z) ↔ sector n z ∧ 0 < z.im := by
  have hc := cos_pos hn
  have hs := sin_pos hn
  rw [leg,X,Y,div_pos_iff_of_pos_right hs,div_le_div_iff₀ hs hc,div_le_iff₀ hc]
  rw [one_mul,mul_comm z.im,mul_comm (-z.re),mul_neg,← neg_mul,sector]
  constructor
  · rintro ⟨h,k,l⟩
    rw [abs_of_pos h]
    exact ⟨⟨by simpa only [neg_neg] using neg_le_neg l,k⟩,h⟩
  · rintro ⟨⟨h,k⟩,l⟩
    rw [abs_of_pos l] at k
    exact ⟨l,k,by simpa only [neg_neg] using neg_le_neg h⟩

theorem leg_neg_iff (hn : 5 ≤ n) : leg (X n z) (-Y n z) ↔ sector n z ∧ z.im < 0 := by
  simpa only [X,Y,sector,conj_re,conj_im,neg_div,abs_neg,neg_pos] using leg_iff (z := conj z) hn

namespace Parameters
variable (P : Parameters n M)
include P

theorem vertex_shift (hM : n ∣ M) (ha : a^n = 1) {b : ℂ} (hb : b^n = 1)
    (hr : b.re = -Real.cos (alpha n)) : ∃ d ∈ shifts n M, ∀ z,
      X n (a*(z+d)) = X n (a*z) - 1/4 ∧ Y n (a*(z+d)) = Y n (a*z) - Y n b / 4 := by
  refine ⟨-(a⁻¹ * b/4), (shifts n M).neg_mem (P.quarter_shift hM
    (by rw [mul_pow,inv_pow,ha,hb,inv_one,one_mul])), fun z => ?_⟩
  rw [mul_add,mul_neg,← mul_div_assoc,← mul_assoc,mul_inv_cancel₀ (P.root_ne_zero ha),
    one_mul,← sub_eq_add_neg]
  simp only [X,Y,sub_re,sub_im,Complex.div_ofNat_re,Complex.div_ofNat_im,hr]
  constructor
  · simp only [neg_div,neg_neg,add_div,div_right_comm (Real.cos _) 4,
      div_self (cos_pos P.large).ne',neg_add_rev,sub_eq_add_neg,add_comm]
  · rw [sub_div,div_right_comm b.im]

theorem halves (hM : n ∣ M) (ha : a^n = 1) :
    Paired n M (fun z => bit (sector n (a*z) ∧ 0 < (a*z).im)) ∧
    Paired n M (fun z => bit (sector n (a*z) ∧ (a*z).im < 0)) := by
  have hr := P.prim.pow_eq_one
  obtain ⟨d,hd,hu⟩ := P.vertex_shift hM ha hr (rot_parts P.large).1
  obtain ⟨e,he,hv⟩ := P.vertex_shift hM ha (b := conj (rot n))
    (by rw [← map_pow,hr,map_one]) (rot_parts P.large).1
  have h : Y n (rot n) = 1 := by rw [Y,(rot_parts P.large).2,div_self (sin_pos P.large).ne']
  have k : Y n (conj (rot n)) = -1 := by rw [Y,conj_im,neg_div]; exact congrArg Neg.neg h
  simp only [h] at hu
  simp only [k,neg_div,sub_neg_eq_add] at hv
  have hx := Form.X (n := n) (Flat.id.mul a)
  have hy := Form.Y (n := n) (Flat.id.mul a)
  constructor
  · simpa only [leg_iff P.large] using Paired.triangle P hx hy
      (fun _ t => P.sector_body ha ((leg_iff P.large).mp t).1) hd he hu hv
  · simp only [← leg_neg_iff P.large]
    apply Paired.triangle P hx hy.negate
      (fun _ t => P.sector_body ha ((leg_neg_iff P.large).mp t).1) he hd
    · exact fun z => ⟨(hv z).1,by rw [(hv z).2,neg_add_rev,add_comm,sub_eq_add_neg]⟩
    · exact fun z => ⟨(hu z).1,by rw [(hu z).2,neg_sub,sub_eq_neg_add]⟩

theorem full_sector (hM : n ∣ M) (ha : a^n = 1) :
    Paired n M (fun z => bit (sector n (a*z))) := by
  obtain ⟨hu,hl⟩ := P.halves hM ha
  apply (hu.add hl).congr
  filter_upwards [clean_mul (P.root_ne_zero ha) 0] with z h
  simp only [Pi.add_apply]
  rcases h.2.lt_or_gt with k|k
  · simp only [k,k.asymm,and_false,and_true,bit_false,zero_add]
  · simp only [k,k.asymm,and_false,and_true,bit_false,add_zero]

theorem upper_sector (hM : n ∣ M) (ha : a^n = 1) :
    Paired n M (fun z => bit (sector n (a*z) ∧ 0 < z.im)) := by
  by_cases he : a = 1
  · subst a
    simpa only [one_mul] using (P.halves hM ha).1
  have hh : ∀ᶠ z in clean n M, (sector n (a*z) ∧ 0 < z.im) ↔ sector n (a*z) ∧ 0 < a.im := by
    filter_upwards [clean_im] with z hz
    exact and_congr_right fun h => P.sector_above ha he h hz
  by_cases hu : 0 < a.im
  · apply (P.full_sector hM ha).congr
    filter_upwards [hh] with z hz
    simp only [hz,hu,and_true]
  apply Paired.zero.congr
  filter_upwards [hh] with z hz
  simp only [hz,hu,and_false,bit_false,Pi.zero_apply]

theorem upper_paired (hM : n ∣ M) : Paired n M (fun z => bit (z ∈ body n ∧ 0 < z.im)) := by
  apply (Paired.sum univ (fun i : Fin n => P.upper_sector hM (P.pow_root i.val))).congr
  filter_upwards [P.unique_sector] with z h
  rw [Finset.sum_apply (M := fun _ : ℂ => ZMod 2)]
  by_cases hz : z ∈ body n
  · obtain ⟨i,hi⟩ := P.fan (P.half_planes.mp hz)
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · simp only [hz,hi]
    intro j _ hji
    simp only [show ¬sector n (rot n ^ j.val*z) from fun he => hji (h _ _ he hi),false_and,bit_false]
  · rw [sum_eq_zero]
    · simp [hz]
    intro i _
    simp only [show ¬sector n (rot n ^ i.val*z) from fun he => hz (P.sector_body (P.pow_root _) he),
      false_and,bit_false]
end Parameters
end OddFour
