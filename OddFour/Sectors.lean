module

public import OddFour.Clean

@[expose] public section

/-! `finite.md`, lines 102–110. A radial projection to the vertical side
identifies a sector by minimum real part. Off the tie lines, comparison with
the conjugate direction determines which sectors lie above the real axis. -/
noncomputable section
open Complex Filter Set
open scoped ComplexConjugate
namespace OddFour
variable {n M : ℕ} {a b z : ℂ}

theorem sector_min (P : Parameters n M) (h : sector n z) (ha : a^n = 1) :
    z.re ≤ (a*z).re := by
  have hc := cos_pos P.large
  have hs := sin_pos P.large
  have hx : z.re ≤ 0 := by nlinarith only [h.2,mul_nonneg hc.le (abs_nonneg z.im),hs]
  rcases hx.eq_or_lt with hx|hx
  · have hi : z.im = 0 := abs_nonpos_iff.mp (le_of_mul_le_mul_left (by simpa [hx] using h.2) hc)
    simp [show z = 0 from Complex.ext hx hi]
  let t := Real.cos (alpha n) / (-z.re)
  have ht : 0 < t := div_pos hc (by linarith)
  have he : t * z.re = -Real.cos (alpha n) := by unfold t; field_simp [hx.ne]
  have hmem : sector n (t • z) := by
    simp only [sector,smul_re,smul_im,smul_eq_mul,he,abs_mul,abs_of_pos ht]
    exact ⟨le_rfl,by linarith only [mul_le_mul_of_nonneg_left h.2 ht.le,
                       congrArg (· * Real.sin (alpha n)) he]⟩
  have hl := left_bound P.large P.odd (P.body_mul_root ha (sector_mem P.large P.odd hmem))
  rw [Pentagon.complexToPlane_apply_zero,mul_smul_comm,smul_re,smul_eq_mul,← he] at hl
  exact le_of_mul_le_mul_left hl ht

namespace Parameters
variable (P : Parameters n M)
include P

theorem root_ne_zero (ha : a^n = 1) : a ≠ 0 := by
  rintro rfl
  rw [zero_pow P.npos.ne'] at ha
  exact zero_ne_one ha

theorem sector_compare (ha : a^n = 1) (hb : b^n = 1) (h : sector n (a*z)) :
    (a*z).re ≤ (b*z).re := by
  have he := sector_min P h (a := b * a⁻¹) (by rw [mul_pow,inv_pow,ha,hb,inv_one,one_mul])
  rwa [mul_assoc,inv_mul_cancel_left₀ (P.root_ne_zero ha)] at he

theorem sector_body (ha : a^n = 1) (h : sector n (a*z)) : z ∈ body n := by
  have h' := P.body_mul_root (a := a⁻¹) (by rw [inv_pow,ha,inv_one]) (sector_mem P.large P.odd h)
  rwa [inv_mul_cancel_left₀ (P.root_ne_zero ha)] at h'

theorem unique_sector : ∀ᶠ z in clean n M,
    ∀ i j : Fin n, sector n (rot n ^ i.val * z) → sector n (rot n ^ j.val * z) → i = j := by
  apply eventually_all.mpr; intro i
  apply eventually_all.mpr; intro j
  by_cases he : i = j
  · exact Eventually.of_forall fun _ _ _ => he
  have hn : rot n^i.val - rot n^j.val ≠ 0 :=
    sub_ne_zero.mpr fun h => he (Fin.ext (P.prim.pow_inj i.isLt j.isLt h))
  filter_upwards [clean_mul hn 0] with z hz hi hj
  have h := le_antisymm (P.sector_compare (P.pow_root _) (P.pow_root _) hi)
    (P.sector_compare (P.pow_root _) (P.pow_root _) hj)
  exact (hz.1 (by rw [sub_mul,sub_re,h,sub_self])).elim

theorem nonreal_root (ha : a^n = 1) (hne : a ≠ 1) : a.im ≠ 0 := by
  intro h
  have hu : ‖a‖ = 1 := (pow_left_inj₀ (norm_nonneg a) zero_le_one P.npos.ne').mp
    (by rw [← norm_pow,ha,norm_one,one_pow])
  have hs := unit_sq hu
  rw [h,zero_pow (by decide : 2 ≠ 0),add_zero] at hs
  rcases sq_eq_one_iff.mp hs with h'|h'
  · exact hne (Complex.ext h' h)
  · rw [show a = -1 from Complex.ext (by simpa) (by simpa),P.odd.neg_one_pow] at ha
    norm_num at ha

theorem sector_above (ha : a^n = 1) (hne : a ≠ 1) (h : sector n (a*z)) (hz : z.im ≠ 0) :
    0 < z.im ↔ 0 < a.im := by
  have h' := P.sector_compare ha (b := conj a) (by rw [← map_pow,ha,map_one]) h
  rw [mul_re,mul_re,conj_re,conj_im] at h'
  have hh : 0 ≤ a.im * z.im := by linarith
  exact ⟨fun hp => lt_of_le_of_ne (nonneg_of_mul_nonneg_left hh hp) (P.nonreal_root ha hne).symm,
    fun hp => lt_of_le_of_ne (nonneg_of_mul_nonneg_right hh hp) hz.symm⟩
end Parameters
end OddFour
