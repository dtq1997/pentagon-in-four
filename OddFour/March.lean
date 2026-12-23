module

public import OddFour.Grid

@[expose] public section

/-! March along a rectangular grid in the *input* coordinates. On the
output side these are exactly the transported lattices of `finite.md`. -/
noncomputable section
open Complex Pentagon
namespace OddFour
variable {n M : ℕ} {g : Rigid} {a : ℂ} {C B : ℝ}

@[simp] theorem reach_tr (M : ℕ) (a : ℂ) : reach M (tr a) = scaleNorm M a := by simp [reach]

theorem norm_zsmul_mono (M : ℕ) (a : ℂ) {i j : ℤ} (h : |i| ≤ |j|) :
    scaleNorm M (i • a) ≤ scaleNorm M (j • a) := by
  simp only [scaleNorm,zsmul_eq_mul,norm_mul,Complex.norm_intCast]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact_mod_cast h

theorem tr_mem_zsmul (ha : tr a ∈ motionGroup n M) (i : ℤ) : tr (i • a) ∈ motionGroup n M := by
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih => rw [add_smul,one_smul,tr_add]; exact Subgroup.mul_mem _ ih ha
  | pred i ih => rw [sub_smul,one_smul,sub_eq_add_neg,tr_add,tr_neg]
                 exact Subgroup.mul_mem _ ih (Subgroup.inv_mem _ ha)

theorem Parameters.march (P : Parameters n M) (hg : g ∈ motionGroup n M)
    (hs : Short n M 6 (tr a)) (i : ℤ) (hb : 3*n+6 + reach M g + scaleNorm M (i • a) ≤ C) :
    Route n M C g (g * tr (i • a)) := by
  have hm (j : ℤ) := (motionGroup n M).mul_mem hg (tr_mem_zsmul hs.mem j)
  have hr (j : ℤ) : reach M (g * tr (j • a)) ≤ reach M g + scaleNorm M (j • a) := by
    simpa only [reach_tr] using reach_mul M g (tr (j • a))
  induction i using Int.induction_on with
  | zero => simp only [zero_smul,tr_zero,mul_one]; exact .refl _
  | succ i ih =>
    have hh := norm_zsmul_mono M a (i := i) (j := (i : ℤ)+1) (by rw [abs_of_nonneg (by omega),abs_of_nonneg (by omega)]; omega)
    rw [add_smul,one_smul,tr_add,← mul_assoc]
    exact (ih (by linarith)).trans (P.right_step (hm i) hs (by linarith [hr i]))
  | pred i ih =>
    have hh := norm_zsmul_mono M a (i := -(i : ℤ)) (j := -(i : ℤ)-1) (by rw [abs_of_nonpos (by omega),abs_of_nonpos (by omega)]; omega)
    have hp := P.right_step (hm (-i-1)) hs (C := C) (by linarith [hr (-i-1)])
    rw [mul_assoc,← tr_add,sub_smul,one_smul,sub_add_cancel] at hp
    rw [sub_smul,one_smul]
    exact (ih (by linarith)).trans hp.symm

namespace Grid
variable (D : Grid n M)

def vec (i j : ℤ) := i • (D.w : ℂ) + j • ((D.h : ℂ)*I)

@[simp] theorem vec_zero : D.vec 0 0 = 0 := by simp [vec]
@[simp] theorem vec_re (i j : ℤ) : (D.vec i j).re = i*D.w := by simp [vec]
@[simp] theorem vec_im (i j : ℤ) : (D.vec i j).im = j*D.h := by simp [vec]

theorem vec_add (i j k l : ℤ) : D.vec (i+k) (j+l) = D.vec i j + D.vec k l := by
  simp only [vec,add_smul]; abel

theorem mem (i j : ℤ) : tr (D.vec i j) ∈ motionGroup n M := by
  rw [vec,tr_add]
  exact Subgroup.mul_mem _ (tr_mem_zsmul D.horiz.mem _) (tr_mem_zsmul D.vert.mem _)

theorem connect (P : Parameters n M) (hg : g ∈ motionGroup n M) (i j : ℤ)
    (h₁ : reach M g ≤ B) (h₂ : reach M (g * tr (D.vec i j)) ≤ B)
    (hc : 3*n+6+5*B ≤ C) : Route n M C g (g * tr (D.vec i j)) := by
  have hB : 0 ≤ B := le_trans (by unfold reach scaleNorm; positivity) h₁
  have h := reach_mul M g⁻¹ (g * tr (D.vec i j))
  rw [inv_mul_cancel_left,reach_inv,reach_tr] at h
  have hx : scaleNorm M (i • (D.w : ℂ)) ≤ scaleNorm M (D.vec i j) := by
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact le_trans (by simp [← Complex.ofReal_intCast,← ofReal_mul]) (abs_re_le_norm (D.vec i j))
  have hy : scaleNorm M (j • ((D.h : ℂ)*I)) ≤ scaleNorm M (D.vec i j) := by
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact le_trans (by simp [zsmul_eq_mul,← mul_assoc,← Complex.ofReal_intCast,← ofReal_mul])
      (abs_im_le_norm (D.vec i j))
  rw [vec,tr_add,← mul_assoc]
  apply (P.march hg D.horiz i (C := C) (by linarith)).trans
  apply P.march (Subgroup.mul_mem _ hg (tr_mem_zsmul D.horiz.mem i)) D.vert
  have he := reach_mul M g (tr (i • (D.w : ℂ)))
  rw [reach_tr] at he
  linarith

theorem change_offset (P : Parameters n M) (hg : g ∈ motionGroup n M) (i j k l : ℤ)
    (h₁ : reach M (g * tr (D.vec i j)) ≤ B) (h₂ : reach M (g * tr (D.vec k l)) ≤ B)
    (hc : 3*n+6+5*B ≤ C) : Route n M C (g * tr (D.vec i j)) (g * tr (D.vec k l)) := by
  have h : g * tr (D.vec i j) * tr (D.vec (k-i) (l-j)) = g * tr (D.vec k l) := by
    rw [mul_assoc,← tr_add,← D.vec_add,add_sub_cancel,add_sub_cancel]
  rw [← h] at h₂ ⊢
  exact D.connect P (Subgroup.mul_mem _ hg (D.mem _ _)) _ _ h₁ h₂ hc
end Grid
end OddFour
