module

public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! A rational real part forces a root of unity to be a fourth or sixth root. -/
namespace RegThree
open Complex
open scoped ComplexConjugate

theorem rational_root {n : ℕ} {r : ℂ} (hn : 0 < n) (h : r^n = 1)
    {q : ℚ} (hq : (q : ℝ) = r.re) (h4 : r^4 ≠ 1) : r^6 = 1 := by
  have hu := norm_eq_one_of_pow_eq_one h hn.ne'
  have hi : IsIntegral ℤ (2*q) := by
    apply (isIntegral_algebraMap_iff (B := ℂ)).mp
    have ht : algebraMap ℚ ℂ (2*q) = r + conj r := by
      rw [add_conj,← hq]; push_cast; rfl
    rw [ht]
    exact (IsIntegral.of_pow hn (by rw [h]; exact isIntegral_one)).add
      (IsIntegral.of_pow hn (by rw [← map_pow,h,map_one]; exact isIntegral_one))
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have he : (a : ℝ) = 2*r.re := by
    rw [← hq]; exact_mod_cast (show (a : ℚ) = 2*q from ha)
  have hab : |a| ≤ 2 := by
    have h' := abs_re_le_norm r
    rw [hu] at h'
    have : |(a : ℝ)| ≤ 2 := by
      rw [he,abs_mul,abs_of_pos zero_lt_two]
      exact mul_le_of_le_one_right zero_le_two h'
    exact_mod_cast this
  have quad : r^2+1 = (a : ℂ)*r := by
    have ht : (a : ℂ) = r + conj r := by rw [add_conj,← he]; simp
    rw [ht,add_mul,conj_mul',hu]; simp [sq]
  have ⟨lo,hi'⟩ := abs_le.mp hab
  interval_cases a <;> norm_num at quad
  · have hr : r = -1 := by
      have hs : (r + 1)^2 = 0 := by linear_combination quad
      exact eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hs)
    rw [hr]; norm_num
  · have h3 : r^3 = 1 := by linear_combination (r-1)*quad
    rw [show 6 = 3*2 by rfl,pow_mul,h3,one_pow]
  · exact False.elim (h4 (by rw [show 4 = 2*2 by rfl,pow_mul,eq_neg_of_add_eq_zero_left quad,neg_sq,one_pow]))
  · have h3 : r^3 = -1 := by linear_combination (r+1)*quad
    rw [show 6 = 3*2 by rfl,pow_mul,h3,neg_sq,one_pow]
  · have hr : r = 1 := by
      have hs : (r - 1)^2 = 0 := by linear_combination quad
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
    rw [hr,one_pow]
end RegThree
