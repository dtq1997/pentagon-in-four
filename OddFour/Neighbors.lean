module

public import OddFour.Vertices

@[expose] public section

/-! `finite.md` lines 55–68. A vertical slice is symmetric. The triangle
with vertices 1, r, r⁻¹ supplies the whole small rectangle that is needed. -/
noncomputable section
open Complex Pentagon Set
open scoped ComplexConjugate
namespace OddFour
variable {n M : ℕ}

def body (n : ℕ) : Set ℂ := complexToPlane ⁻¹' polygon n

theorem body_convex (n : ℕ) : Convex ℝ (body n) :=
  (convex_convexHull ℝ _).linear_preimage complexToPlane.toLinearEquiv.toLinearMap

@[simp] theorem conj_mem_body {z : ℂ} : conj z ∈ body n ↔ z ∈ body n := by
  change complexToPlane (conj z) ∈ polygon n ↔ _
  rw [← reflect_complex,reflect_mem_polygon_iff]; rfl

theorem vertical {z w : ℂ} (hz : z ∈ body n) (hx : w.re = z.re) (hy : |w.im| ≤ |z.im|) :
    w ∈ body n := by
  suffices h : ∀ v : ℂ, v ∈ body n → w.re = v.re → |w.im| ≤ v.im → w ∈ body n by
    rcases le_total 0 z.im with hp|hp
    · exact h z hz hx (by rwa [abs_of_nonneg hp] at hy)
    · exact h _ (conj_mem_body.mpr hz) (by simpa) (by simpa [abs_of_nonpos hp] using hy)
  intro v hv hx hy
  rcases (abs_nonneg _).trans hy |>.eq_or_lt with h|h
  · rwa [show w = v from Complex.ext hx (by have := abs_le.mp hy; linarith)]
  let t := (v.im + w.im) / (2 * v.im)
  have ha := abs_le.mp hy
  have h₁ : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have h₂ : t ≤ 1 := (div_le_iff₀ (by linarith : 0 < 2*v.im)).mpr (by linarith)
  have he : w = t • v + (1-t) • conj v := by
    apply Complex.ext
    · simp [hx]; ring
    · simp only [add_im,smul_im,smul_eq_mul,conj_im,t]; field_simp; ring
  rw [he]
  exact body_convex n hv (conj_mem_body.mpr hv) h₁ (sub_nonneg.mpr h₂) (by ring)

theorem wedge_mem (hn : 5 ≤ n) (ho : Odd n) {z : ℂ}
    (hl : -Real.cos (alpha n) ≤ z.re) (hr : z.re ≤ 1)
    (hy : |z.im| * (1 + Real.cos (alpha n)) ≤ (1-z.re)*Real.sin (alpha n)) :
    z ∈ body n := by
  have hn' : 0 < n := by omega
  have h₁ : (1 : ℂ) ∈ body n := subset_convexHull ℝ _ (root_vertex hn' (one_pow _))
  have h₂ : rot n ∈ body n := subset_convexHull ℝ _ (root_vertex hn' (rot_primitive hn' ho).pow_eq_one)
  let t := (1-z.re)/(1 + Real.cos (alpha n))
  have hp := cos_pos hn
  have h₃ : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have h₄ : t ≤ 1 := (div_le_iff₀ (by linarith : 0 < 1 + Real.cos (alpha n))).mpr (by linarith)
  apply vertical (body_convex n h₂ h₁ h₃ (sub_nonneg.mpr h₄) (by ring))
  · simp only [add_re,smul_re,smul_eq_mul,one_re,(rot_parts hn).1,t]; field_simp; ring
  · apply le_trans _ (le_abs_self _)
    simp only [add_im,smul_im,smul_eq_mul,one_im,(rot_parts hn).2,mul_zero,add_zero,t]
    rwa [div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < 1 + Real.cos (alpha n))]

def height (n M : ℕ) := Real.sin (alpha n) / (2 * M)

theorem height_pos (hn : 5 ≤ n) (hm : 0 < M) : 0 < height n M :=
  div_pos (sin_pos hn) (by positivity)

theorem height_le (hn : 5 ≤ n) (hm : 0 < M) : height n M ≤ Real.sin (alpha n) / 2 := by
  have h : (1 : ℝ) ≤ M := by exact_mod_cast hm
  exact div_le_div_of_nonneg_left (sin_pos hn).le (by norm_num) (by linarith)

theorem delta_parts (hn : 5 ≤ n) (M : ℕ) : (delta n M).re = 0 ∧ (delta n M).im = height n M := by
  have he : delta n M = (rot n - conj (rot n)) * ((4 * (M : ℝ))⁻¹ : ℝ) := by simp [delta,div_eq_mul_inv]
  rw [he]
  simp only [mul_re,mul_im,sub_re,sub_im,conj_re,conj_im,ofReal_re,ofReal_im,(rot_parts hn).2]
  constructor
  · ring
  · unfold height
    by_cases h : (M : ℝ) = 0
    · simp [h]
    field_simp
    ring

theorem pivot_im (hn : 5 ≤ n) (M : ℕ) : (pivot n M).im = height n M / 2 := by
  change complexToPlane (pivot n M) 1 = _
  rw [pivot_eq]
  change Real.sin (angle n) / (4 * M) = _
  rw [angle_eq hn,Real.sin_pi_sub,height,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev,mul_inv_rev]
  ring

def go (n M : ℕ) (z : ℂ) := pivot n M + rot n * (z - pivot n M)
def back (n M : ℕ) (z : ℂ) := pivot n M + (rot n)⁻¹ * (z - pivot n M)

@[simp] theorem go_back (z : ℂ) : go n M (back n M z) = z := by
  rw [go,back,add_sub_cancel_left,← mul_assoc,mul_inv_cancel₀ (rot_ne _),one_mul,add_sub_cancel]
@[simp] theorem back_go (z : ℂ) : back n M (go n M z) = z := by
  rw [back,go,add_sub_cancel_left,← mul_assoc,inv_mul_cancel₀ (rot_ne _),one_mul,add_sub_cancel]

theorem go_eq (z : ℂ) : go n M z = rot n * (z - delta n M) :=
  complexToPlane.injective ((turn_complex _ _ _).symm.trans (turn_delta _ _ _))

theorem back_eq (z : ℂ) : back n M z = (rot n)⁻¹ * z + delta n M := by
  apply Function.LeftInverse.injective (show Function.LeftInverse (back n M) (go n M) from back_go)
  rw [go_back,go_eq,add_sub_cancel_right,← mul_assoc,mul_inv_cancel₀ (rot_ne _),one_mul]

namespace Parameters
variable (P : Parameters n M)
include P

theorem negative_back {z : ℂ} (hz : z ∈ body n) (hg : (back n M z).im < 0) : back n M z ∈ body n := by
  have hd := height_pos P.large P.pos
  rw [back_eq,add_im,(delta_parts P.large M).2] at hg
  rw [back_eq]
  apply vertical (z := (rot n)⁻¹ * z) (inv_rot_mem hz P.large P.odd)
  · rw [add_re,(delta_parts P.large M).1,add_zero]
  · rw [add_im,(delta_parts P.large M).2,abs_of_neg hg,abs_of_neg (by linarith)]
    linarith

theorem negative_go {z : ℂ} (hz : z ∈ body n) (hp : 0 < z.im) (hg : (go n M z).im < 0) :
    go n M z ∈ body n := by
  have hd := height_pos P.large P.pos
  obtain ⟨hr,hi⟩ := delta_parts P.large M
  rw [go_eq] at hg ⊢
  apply mul_rot_mem _ P.large P.odd
  rcases le_total (height n M) z.im with h|h
  · apply vertical hz
    · rw [sub_re,hr,sub_zero]
    · rw [sub_im,hi,abs_of_nonneg (sub_nonneg.mpr h),abs_of_pos hp]; linarith
  have hc := cos_pos P.large
  have hs := sin_pos P.large
  rw [mul_im,sub_re,hr,sub_zero,sub_im,hi,(rot_parts P.large).1,(rot_parts P.large).2] at hg
  have hx : z.re < 0 := by by_contra! he; nlinarith
  apply wedge_mem P.large P.odd
  · rw [sub_re,hr,sub_zero]; exact left_bound P.large P.odd hz
  · rw [sub_re,hr]; linarith
  · rw [sub_re,hr,sub_im,hi,abs_of_nonpos (by linarith)]
    nlinarith [height_le P.large P.pos,Real.cos_le_one (alpha n)]

end Parameters
end OddFour
