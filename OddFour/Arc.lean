module

public import OddFour.Circles

@[expose] public section

/-! Two tests for an exterior circle in `finite.md` lines 43–53. The sign
statement also covers equality on the axis, so no genericity is needed. -/
noncomputable section
open Complex Set
open scoped ComplexConjugate
namespace OddFour
variable {n M : ℕ} {K : ℝ} {z w : ℂ}

def doublePositive (n M : ℕ) (z : ℂ) := 0 ≤ z.im ∧ 0 ≤ (go n M z).im

structure Exterior (n M : ℕ) (K : ℝ) : Prop extends Parameters n M where
  positive : 0 < K
  unique : ∀ {z w}, outside n M K z → circle n M z w →
    doublePositive n M z → doublePositive n M w → z = w
  strip : ∀ {z w}, outside n M K z → circle n M z w →
    |z.im| ≤ height n M → |w.im| ≤ height n M → z = w

theorem margin_smul (n : ℕ) (u v : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    margin n (t • u,t • v) = t * margin n (u,v) := by
  simp only [margin,slack,mul_smul_comm,smul_im,smul_eq_mul,abs_mul,abs_of_nonneg ht,
    mul_min_of_nonneg _ _ ht,mul_max_of_nonneg _ _ ht,mul_neg]

namespace Parameters
variable (P : Parameters n M)
include P

theorem margin_lower {ε : ℝ} (he : ∀ u v : ℂ, ‖u‖ = 1 → ‖v‖ = 1 →
    (u * conj v).re ∈ Icc (-Real.cos (alpha n)) (Real.cos (2 * alpha n)) → ε ≤ margin n (u,v))
    (h : circle n M z w) (hne : z ≠ w) :
    ε * radius n M z ≤ margin n (w - pivot n M,z - pivot n M) := by
  obtain ⟨a,ha,ea⟩ := h
  have h₁ : a ≠ 1 := fun he => hne (sub_left_inj.mp (by rw [ea,he,one_mul] :
    w - pivot n M = z - pivot n M)).symm
  have h₂ : z - pivot n M ≠ 0 := fun he => hne (sub_left_inj.mp (by rw [ea,he,mul_zero] :
    w - pivot n M = z - pivot n M)).symm
  let t := ‖z - pivot n M‖
  have ht : 0 < t := norm_pos_iff.mpr h₂
  let u := t⁻¹ • (z - pivot n M)
  have hu : ‖u‖ = 1 := by rw [show u = _ from rfl,norm_smul,Real.norm_of_nonneg (by positivity)]; exact inv_mul_cancel₀ ht.ne'
  have hv : ‖a * u‖ = 1 := by
    rw [norm_mul,hu,mul_one]
    exact (pow_left_inj₀ (norm_nonneg a) zero_le_one P.npos.ne').mp (by rw [← norm_pow,ha,norm_one,one_pow])
  have hc : a * u * conj u = a := by rw [mul_assoc,mul_conj,normSq_eq_norm_sq,hu,one_pow,ofReal_one,mul_one]
  have hl := he _ _ hv hu (by rw [hc]; exact root_bound P.large P.odd ha h₁)
  have heu : t • u = z - pivot n M := smul_inv_smul₀ ht.ne' _
  have hev : t • (a*u) = w - pivot n M := by rw [← mul_smul_comm,heu,ea]
  have hh := mul_le_mul_of_nonneg_left hl ht.le
  rw [← margin_smul _ _ _ ht.le,heu,hev,mul_comm t] at hh
  exact hh

theorem slack_upper (h : doublePositive n M z) : slack n (z - pivot n M) ≤ 2 * height n M := by
  obtain ⟨h₁,h₂⟩ := h
  rw [go,add_im,pivot_im P.large] at h₂
  rw [slack,sub_im,pivot_im P.large,max_le_iff]
  have := height_pos P.large P.pos
  constructor <;> linarith

theorem strip_upper (h : |z.im| ≤ height n M) : |(z - pivot n M).im| ≤ 2 * height n M := by
  rw [sub_im,pivot_im P.large,abs_le]
  rw [abs_le] at h
  constructor <;> linarith
end Parameters

theorem exterior_cut (hn : 5 ≤ n) (ho : Odd n) : ∃ K : ℝ, 0 < K ∧ ∀ M : ℕ, 0 < M → Exterior n M K := by
  obtain ⟨ε,he,he'⟩ := uniform_margin hn
  obtain ⟨b,hb,hb'⟩ := inner_size hn ho
  let K := 2 / ε / b
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K,hk,?_⟩
  intro M hm
  let P : Parameters n M := ⟨hn,ho,hm⟩
  have same {z w : ℂ} (hz : outside n M K z) (h : circle n M z w)
      (hu : margin n (w - pivot n M,z - pivot n M) ≤ 2 * height n M) : z = w := by
    by_contra hne
    apply hz
    apply hb'
    have hh := (P.margin_lower he' h hne).trans hu
    have hd := P.height_bound
    have hK : b * K = 2 / ε := mul_div_cancel₀ _ hb.ne'
    rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div,div_le_iff₀ hk,hK,
      le_div_iff₀ he]
    unfold radius at hh
    nlinarith only [hd,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) M)]
  refine ⟨P,hk,?_,?_⟩
  · intro z w hz h ha hb
    exact same hz h (min_le_of_right_le (max_le (P.slack_upper hb) (P.slack_upper ha)))
  · intro z w hz h ha hb
    exact same hz h (min_le_of_left_le (max_le (P.strip_upper hb) (P.strip_upper ha)))

end OddFour
