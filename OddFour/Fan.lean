module

public import OddFour.Outer

@[expose] public section

/-! `finite.md` lines 75–82 and 102–110. The sector over the vertical side
is characterised by its two rays and its vertical support. Its rotations
cover the polygon. This also supplies a finite half-plane test for membership. -/
noncomputable section
open Complex Set Pentagon
open scoped ComplexConjugate
namespace OddFour
variable {n M : ℕ} {z : ℂ}

def sector (n : ℕ) (z : ℂ) : Prop := -Real.cos (alpha n) ≤ z.re ∧
    Real.cos (alpha n) * |z.im| ≤ -Real.sin (alpha n) * z.re

theorem sector_mem (hn : 5 ≤ n) (ho : Odd n) (hz : sector n z) : z ∈ body n := by
  obtain ⟨hl,hy⟩ := hz
  have hc := cos_pos hn
  have hs := sin_pos hn
  have hx : z.re ≤ 0 := by nlinarith [abs_nonneg z.im]
  have hh : |z.im| ≤ Real.sin (alpha n) := by
    apply le_of_mul_le_mul_left _ hc
    nlinarith
  apply wedge_mem hn ho hl (by linarith)
  linarith

theorem sector_of_min (hn : 5 ≤ n) (hl : -Real.cos (alpha n) ≤ z.re)
    (h₁ : z.re ≤ (rot n ^ 2 * z).re) (h₂ : z.re ≤ (conj (rot n ^ 2) * z).re) :
    sector n z := by
  obtain ⟨hc,hs⟩ := rot_parts hn
  simp only [sq,mul_re,mul_im,conj_re,conj_im,hc,hs] at h₁ h₂
  have h := Real.sin_sq_add_cos_sq (alpha n)
  refine ⟨hl,?_⟩
  apply le_of_mul_le_mul_left _ (sin_pos hn)
  rcases le_total 0 z.im with hy|hy
  · rw [abs_of_nonneg hy]
    nlinarith only [h₂,congrArg (· * z.re) h]
  · rw [abs_of_nonpos hy]
    nlinarith only [h₁,congrArg (· * z.re) h]

namespace Parameters
variable (P : Parameters n M)
include P

theorem minimum_direction (z : ℂ) : ∃ i : Fin n, ∀ a : ℂ, a^n = 1 →
    (rot n ^ i.val * z).re ≤ (a * z).re := by
  let _ : NeZero n := ⟨P.npos.ne'⟩
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_min_image (fun j : Fin n => (rot n ^ j.val * z).re)
    Finset.univ_nonempty
  refine ⟨i,?_⟩
  intro a ha
  obtain ⟨j,hj,rfl⟩ := P.prim.eq_pow_of_pow_eq_one ha
  exact hi ⟨j,hj⟩ (Finset.mem_univ _)

theorem pow_root (i : ℕ) : (rot n ^ i)^n = 1 := by
  rw [← pow_mul,Nat.mul_comm,pow_mul,P.prim.pow_eq_one,one_pow]

theorem fan : (∀ i : Fin n, -Real.cos (alpha n) ≤ (rot n ^ i.val * z).re) →
    ∃ i : Fin n, sector n (rot n ^ i.val * z) := by
  intro h
  obtain ⟨i,hi⟩ := P.minimum_direction z
  refine ⟨i,sector_of_min P.large (h i) ?_ ?_⟩
  · rw [← mul_assoc]; apply hi; rw [mul_pow,P.pow_root,P.pow_root,one_mul]
  · rw [← mul_assoc]; apply hi; rw [mul_pow,← map_pow,P.pow_root,P.pow_root,map_one,one_mul]

theorem half_planes : z ∈ body n ↔ ∀ i : Fin n, -Real.cos (alpha n) ≤ (rot n ^ i.val * z).re := by
  constructor
  · intro hz i
    exact left_bound P.large P.odd (P.body_mul_root (P.pow_root i.val) hz)
  · intro h
    obtain ⟨i,hi⟩ := P.fan h
    have hh := P.body_mul_root (a := (rot n ^ i.val)⁻¹) (by rw [inv_pow,P.pow_root,inv_one])
      (sector_mem P.large P.odd hi)
    rwa [inv_mul_cancel_left₀ (pow_ne_zero _ (rot_ne _))] at hh
end Parameters
end OddFour
