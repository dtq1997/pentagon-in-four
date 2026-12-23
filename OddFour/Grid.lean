module

public import OddFour.Route

@[expose] public section

/-! A rectangular sublattice. The two periods are the sum and difference
of the SGSG translation and its conjugate. Each costs at most six units,
and each rotated or reflected period costs at most 3n+6. -/
noncomputable section
open Complex Pentagon
open scoped ComplexConjugate
namespace OddFour
variable {n M : ℕ} {g : Rigid} {a : ℂ} {c : ℝ}

structure Grid (n M : ℕ) where
  w : ℝ
  h : ℝ
  posW : 0 < w
  posH : 0 < h
  horiz : Short n M 6 (tr (w : ℂ))
  vert : Short n M 6 (tr ((h : ℂ)*I))

theorem short_conj (h : Short n M c (tr a)) : Short n M c (tr (conj a)) := by
  have hs := Short.mirror n M
  have he : tr (conj a) = reflectIsometry * tr a * reflectIsometry :=
    act_ext fun z => by simp [act_mul]
  rw [he]
  simpa only [zero_add,add_zero] using (hs.mul h).mul hs

namespace Parameters
variable (P : Parameters n M)
include P

theorem sgsg : Short n M 2 (tr (((rot n)⁻¹ - 1) * delta n M)) := by
  have hs := (Short.mirror n M).mul (Short.goStep P)
  have he : tr (((rot n)⁻¹ - 1) * delta n M) =
      (reflectIsometry * turn n M) * (reflectIsometry * turn n M) := by
    apply act_ext; intro z
    have hd : conj (delta n M) = -delta n M := by
      simp only [delta,map_div₀,map_sub,map_mul,map_ofNat,map_natCast,conj_rot,map_inv₀,inv_inv]
      rw [← neg_div,neg_sub]
    simp only [act_tr,act_mul,act_star,act_turn,go_eq,map_mul,map_sub,conj_rot,
      starRingEnd_self_apply,map_inv₀,inv_inv,map_neg,neg_neg,hd]
    field_simp [rot_ne]; ring
  rw [he]
  exact (hs.mul hs).mono (by norm_num)

theorem grid : Nonempty (Grid n M) := by
  let t := ((rot n)⁻¹ - 1) * delta n M
  have hx : 0 < t.re := by
    simp only [t,← conj_rot,mul_re,sub_re,sub_im,conj_im,one_im,(delta_parts P.large M).1,
      (delta_parts P.large M).2,(rot_parts P.large).2,mul_zero,sub_zero,zero_sub,neg_mul,neg_neg]
    exact mul_pos (sin_pos P.large) (height_pos P.large P.pos)
  have hy : t.im < 0 := by
    simp only [t,← conj_rot,mul_im,sub_re,conj_re,one_re,(delta_parts P.large M).1,
      (delta_parts P.large M).2,(rot_parts P.large).1,mul_zero,add_zero]
    exact mul_neg_of_neg_of_pos (by linarith [cos_pos P.large]) (height_pos P.large P.pos)
  refine ⟨⟨t.re+t.re,-t.im-t.im,by linarith,by linarith,?_,?_⟩⟩
  · rw [show ((t.re+t.re : ℝ) : ℂ) = t + conj t by apply Complex.ext <;> simp,tr_add]
    exact (P.sgsg.mul (short_conj P.sgsg)).mono (by norm_num)
  · rw [show ((-t.im-t.im : ℝ) : ℂ)*I = conj t + -t by apply Complex.ext <;> simp [sub_eq_add_neg],
      tr_add,tr_neg]
    exact ((short_conj P.sgsg).mul P.sgsg.inv).mono (by norm_num)

omit P in
theorem turn_diff (i : ℕ) (z a : ℂ) : act (turn n M ^ i) (z+a) = act (turn n M ^ i) z + rot n ^ i * a := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',pow_succ',act_mul,act_mul,ih,act_turn,act_turn,go_eq,go_eq]; ring

/-- The same finite list of linear parts serves both the lattice correction
and the colouring. Each is realised by a short word. -/
def linearModel (n M : ℕ) (i : Bool × Fin n) : Rigid :=
  if i.1 then reflectIsometry * turn n M ^ i.2.val else turn n M ^ i.2.val

theorem parallel_word (hg : g ∈ motionGroup n M) : ∃ i : Bool × Fin n,
    let k := linearModel n M i
    Short n M n k ∧
    ∀ z w a : ℂ, act g (z+a) - act g z = act k (w+a) - act k w := by
  obtain ⟨x,_,h⟩ := P.represent hg
  have hs := (Short.turns P x.2.val).mono (Nat.cast_le.mpr x.2.isLt.le)
  rcases h with h|h
  · refine ⟨(false,x.2),hs,fun z w a => ?_⟩
    simp only [linearModel,Bool.false_eq_true,↓reduceIte]
    rw [turn_diff,add_sub_cancel_left]
    simp only [act,h,atPoint,LinearIsometryEquiv.symm_apply_apply]; ring
  · refine ⟨(true,x.2),((Short.mirror n M).mul hs).mono (by simp),fun z w a => ?_⟩
    simp only [linearModel,↓reduceIte]
    rw [act_mul,act_mul,turn_diff,act_star,act_star,map_add,add_sub_cancel_left]
    simp only [act,h,atPoint,reflect_complex,LinearIsometryEquiv.symm_apply_apply,← map_sub]
    congr 1; ring

theorem right_step (hg : g ∈ motionGroup n M) (hs : Short n M 6 (tr a))
    {C : ℝ} (hb : 3*n+6 + reach M g ≤ C) : Route n M C g (g * tr a) := by
  obtain ⟨i,hk,he⟩ := P.parallel_word hg
  let k := linearModel n M i
  have ht : k * tr a * k⁻¹ * g = g * tr a := by
    apply act_ext; intro z
    simp only [act_mul,act_tr]
    have h' := he z (act k⁻¹ (act g z)) a
    rw [act_inv'] at h'
    exact sub_left_inj.mp h'.symm
  rw [← ht]
  exact ((hk.mul hs).mul hk.inv).path hg (by linarith)
end Parameters
end OddFour
