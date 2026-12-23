module

public import OddFour.March

@[expose] public section

/-! Fold intermediate positions by right translations. At each prefix `g`
round `g⁻¹ 0` in the fixed input grid; the cost of changing offsets depends
only on the radii of the two endpoints, not on the word or on M. -/
noncomputable section
open Complex Pentagon
namespace OddFour
variable {n M : ℕ} {g : Rigid} {B : ℝ}

theorem floor_gap (x : ℝ) {w : ℝ} (hw : 0 < w) : |x - ⌊x/w⌋ * w| < w := by
  have h := (le_div_iff₀ hw).mp (Int.floor_le (x/w))
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  linarith only [(div_lt_iff₀ hw).mp (Int.lt_floor_add_one (x/w))]

def pathBound (n : ℕ) (B : ℝ) : ℝ := 3*n+6 + 5*(B+2)

namespace Grid
variable (D : Grid n M)

theorem width : D.w * M ≤ 6 := by
  simpa [scaleNorm,abs_of_pos D.posW] using D.horiz.bound

theorem height : D.h * M ≤ 6 := by
  simpa [scaleNorm,abs_of_pos D.posH] using D.vert.bound

theorem near (z : ℂ) : ∃ i j : ℤ, scaleNorm M (z - D.vec i j) ≤ 12 := by
  refine ⟨⌊z.re/D.w⌋,⌊z.im/D.h⌋,?_⟩
  have hx := floor_gap z.re D.posW
  have hy := floor_gap z.im D.posH
  have h := Complex.norm_le_abs_re_add_abs_im (z - D.vec ⌊z.re/D.w⌋ ⌊z.im/D.h⌋)
  rw [sub_re,sub_im,vec_re,vec_im] at h
  have hh := h.trans (add_le_add hx.le hy.le)
  exact (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) M)).trans
    (by rw [add_mul]; linarith only [D.width,D.height])

theorem centered (g : Rigid) : ∃ i j : ℤ, reach M (g * tr (D.vec i j)) ≤ 12 := by
  obtain ⟨i,j,h⟩ := D.near (act g⁻¹ 0)
  refine ⟨i,j,?_⟩
  rw [reach,act_mul,act_tr,zero_add,scaleNorm,← dist_zero_right,
    ← act_inv' g 0,act_dist,dist_comm,dist_eq_norm]
  exact h

def Folded (B : ℝ) (g : Rigid) := ∀ i j : ℤ, reach M (g * tr (D.vec i j)) ≤ B →
    Route n M (pathBound n B) 1 (g * tr (D.vec i j))

theorem advance (P : Parameters n M) (hb : 12 ≤ B) (hg : g ∈ motionGroup n M)
    (ih : D.Folded B g) {k : Rigid} (hk : Short n M 2 k) : D.Folded B (k*g) := by
  obtain ⟨i,j,h⟩ := D.centered g
  have hmem := (motionGroup n M).mul_mem hg (D.mem i j)
  have p := (ih i j (h.trans hb)).trans (hk.path hmem (by unfold pathBound; linarith))
  have h' := (reach_mul M k (g*tr (D.vec i j))).trans (add_le_add hk.bound h)
  rw [← mul_assoc] at p h'
  intro u v hq
  exact p.trans (D.change_offset P (Subgroup.mul_mem _ hk.mem hg) i j u v (B := B+2)
    (by linarith) (by linarith) le_rfl)

theorem fold (P : Parameters n M) (hb : 12 ≤ B) (hg : g ∈ motionGroup n M) : D.Folded B g := by
  induction hg using Subgroup.closure_induction_left with
  | one =>
    intro i j h
    have h₁ : reach M (1 * tr (D.vec 0 0)) ≤ B+2 := by simp; linarith
    have p := D.change_offset P (Subgroup.one_mem _) 0 0 i j h₁ (by linarith) (C := pathBound n B) le_rfl
    simpa only [D.vec_zero,tr_zero,mul_one] using p
  | mul_left k hk u hu ih =>
    apply D.advance P hb hu ih
    rcases hk with rfl|rfl
    · exact (Short.goStep P).mono (by norm_num)
    · exact (Short.mirror n M).mono (by norm_num)
  | inv_mul_cancel k hk u hu ih =>
    apply D.advance P hb hu ih
    rcases hk with rfl|rfl
    · exact (Short.goStep P).inv.mono (by norm_num)
    · exact (Short.mirror n M).inv.mono (by norm_num)
end Grid

theorem Parameters.bounded_route (P : Parameters n M) (hb : 12 ≤ B)
    (hg : g ∈ motionGroup n M) (h : reach M g ≤ B) : Route n M (pathBound n B) 1 g := by
  obtain ⟨D⟩ := P.grid
  simpa only [Grid.vec_zero,tr_zero,mul_one] using D.fold P hb hg 0 0 (by simpa)
end OddFour
