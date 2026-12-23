module

public import OddFour.Criterion
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

/-! The complex coordinates of `finite.md`, lines 20–38. We divide all
coordinates by M from the start, so the motions are precisely `motions n M`.
The two row labels are the inverse images of the two centres. -/
noncomputable section
open Complex Pentagon
open scoped ComplexConjugate
namespace OddFour

structure Parameters (n M : ℕ) : Prop where
  large : 5 ≤ n
  odd : Odd n
  pos : 0 < M

def rot (n : ℕ) : ℂ := exp ((angle n : ℂ) * I)

def pivot (n M : ℕ) : ℂ := (1 + rot n) / (4 * (M : ℂ))

def delta (n M : ℕ) : ℂ := (rot n - (rot n)⁻¹) / (4 * (M : ℂ))

@[simp] theorem rot_re (n : ℕ) : (rot n).re = Real.cos (angle n) := exp_ofReal_mul_I_re _
@[simp] theorem rot_im (n : ℕ) : (rot n).im = Real.sin (angle n) := exp_ofReal_mul_I_im _
@[simp] theorem norm_rot (n : ℕ) : ‖rot n‖ = 1 := (norm_eq_one_iff _).mpr ⟨_,rfl⟩
@[simp] theorem rot_ne (n : ℕ) : rot n ≠ 0 := exp_ne_zero _
@[simp] theorem conj_rot (n : ℕ) : conj (rot n) = (rot n)⁻¹ := (inv_eq_conj (norm_rot _)).symm

theorem pivot_eq (n M : ℕ) : complexToPlane (pivot n M) = center n M := by
  have he : pivot n M = (1 + rot n) / ((4 * (M : ℝ) : ℝ) : ℂ) := by simp [pivot]
  rw [he,div_eq_mul_inv,← Complex.ofReal_inv]
  apply Pentagon.Plane.ext <;> simp only [center,plane_vec_zero,plane_vec_one, complexToPlane_apply_zero,
    complexToPlane_apply_one,mul_re,mul_im,ofReal_re,ofReal_im,add_re,add_im,one_re,one_im,
    rot_re,rot_im,mul_zero,sub_zero,zero_add,div_eq_mul_inv]

theorem reflect_complex (z : ℂ) : reflectIsometry (complexToPlane z) = complexToPlane (conj z) :=
  reflectIsometry_complex z

theorem turn_complex (n M : ℕ) (z : ℂ) : turn n M (complexToPlane z) =
    complexToPlane (pivot n M + rot n * (z - pivot n M)) := by
  rw [turn_apply,← pivot_eq,← map_sub,linearRotate_complex,map_add]; rfl

theorem turn_delta (n M : ℕ) (z : ℂ) : turn n M (complexToPlane z) =
    complexToPlane (rot n * (z - delta n M)) := by
  rw [turn_complex]
  congr 1
  have he := rot_ne n
  unfold pivot delta
  by_cases hm : (M : ℂ) = 0
  · simp [hm]
  field_simp
  ring

theorem rot_primitive {n : ℕ} (hn : 0 < n) (ho : Odd n) : IsPrimitiveRoot (rot n) n := by
  obtain ⟨m,hm⟩ := ho
  have hc : Nat.Coprime m n := by
    rw [hm,Nat.mul_comm 2 m,Nat.coprime_mul_left_add_right]
    exact Nat.coprime_one_right m
  have he : (angle n : ℂ) * I = 2 * (Real.pi : ℂ) * I * (m / (n : ℂ)) := by
    unfold angle
    rw [hm]
    push_cast
    ring
  rw [rot,he]
  exact isPrimitiveRoot_exp_of_coprime _ _ hn.ne' hc

theorem angle_pos {n : ℕ} (hn : 5 ≤ n) : 0 < angle n ∧ angle n < Real.pi := by
  have h : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have h₀ : (0 : ℝ) < n := by linarith
  unfold angle
  exact ⟨div_pos (mul_pos Real.pi_pos (sub_pos.mpr h)) h₀,
    (div_lt_iff₀ h₀).mpr (mul_lt_mul_of_pos_left (by linarith) Real.pi_pos)⟩

namespace Parameters
variable {n M : ℕ} (P : Parameters n M)
include P

theorem prim : IsPrimitiveRoot (rot n) n := rot_primitive (by have := P.large; omega) P.odd

theorem nonreal : conj (pivot n M) ≠ pivot n M := by
  obtain ⟨h₁,h₂⟩ := angle_pos P.large
  have he : 0 < (pivot n M).im := by
    change 0 < complexToPlane (pivot n M) 1
    rw [pivot_eq]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi h₁ h₂)
      (mul_pos (by norm_num) (Nat.cast_pos.mpr P.pos))
  intro h
  have h' := congrArg im h
  rw [conj_im] at h'
  linarith

theorem successive (i : Fin n) : rot n ^ (finRotate n i).val = rot n * rot n ^ i.val := by
  let _ := i.neZero
  have hv : (finRotate n i).val = (i.val + 1) % n := by
    rw [finRotate_apply,Fin.val_add]
    have h := P.large
    rw [Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)]
  rw [hv,← pow_succ']
  have h := pow_mod_orderOf (rot n) (i.val+1)
  rw [← P.prim.eq_orderOf] at h
  exact h

omit P in
def offset (n M : ℕ) (i : Fin n) := (conj (pivot n M) - pivot n M) / rot n ^ i.val

theorem offset_injective : Function.Injective (offset n M) := by
  intro i j h
  unfold offset at h
  rw [div_eq_div_iff (pow_ne_zero _ (rot_ne n)) (pow_ne_zero _ (rot_ne n))] at h
  exact Fin.ext (P.prim.pow_inj i.isLt j.isLt
    (mul_left_cancel₀ (sub_ne_zero.mpr P.nonreal) h.symm))

end Parameters
end OddFour
