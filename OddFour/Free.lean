module

public import OddFour.Orbit

@[expose] public section

/-! The orbit of a generic point modulo mirror pairs is parametrised
bijectively by the connected component of the identity coordinate. -/
noncomputable section
open Complex Pentagon SimpleGraph Set
open scoped ComplexConjugate
namespace OddFour.Parameters
variable {n M : ℕ} (P : Parameters n M) {x y : Coord n}

theorem mirror_inv : reflectIsometry⁻¹ = reflectIsometry := by
  apply inv_eq_of_mul_eq_one_right
  exact IsometryEquiv.ext reflectIsometry_involutive

@[simp] theorem move_ff (p : Plane) : move n M false false p = (turn n M)⁻¹ p := rfl
@[simp] theorem move_ft (p : Plane) : move n M false true p = turn n M p := rfl
@[simp] theorem move_tt (p : Plane) : move n M true true p =
    reflectIsometry ((turn n M)⁻¹ (reflectIsometry p)) := rfl
@[simp] theorem move_tf (p : Plane) : move n M true false p =
    reflectIsometry (turn n M (reflectIsometry p)) := by
  simp only [move,forward,Bool.false_eq_true,↓reduceIte,mul_inv_rev,inv_inv,mirror_inv,
    IsometryEquiv.mul_apply]

theorem represent {g : Plane ≃ᵢ Plane} (hg : g ∈ motionGroup n M) :
    ∃ x, P.frame.X.Reachable P.origin x ∧
      ((∀ p, g p = atPoint M x p) ∨ (∀ p, g p = reflectIsometry (atPoint M x p))) := by
  unfold motionGroup at hg
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨P.origin,.refl _,.inl (fun p => (P.at_origin p).symm)⟩
  | mul_left k hk u _ ih =>
    obtain ⟨x,hx,h⟩ := ih
    rcases hk with rfl | rfl
    · rcases h with h|h
      · exact ⟨_,hx.trans (P.adj_nbr x false true).reachable,
          .inl fun p => by rw [IsometryEquiv.mul_apply,h,P.at_nbr,move_ft]⟩
      · exact ⟨_,hx.trans (P.adj_nbr x true false).reachable,.inr fun p => by
          rw [IsometryEquiv.mul_apply,h,P.at_nbr,move_tf,reflectIsometry_involutive]⟩
    · refine ⟨x,hx,?_⟩
      rcases h with h|h
      · exact .inr fun p => by rw [IsometryEquiv.mul_apply,h]
      · exact .inl fun p => by rw [IsometryEquiv.mul_apply,h,reflectIsometry_involutive]
  | inv_mul_cancel k hk u _ ih =>
    obtain ⟨x,hx,h⟩ := ih
    rcases hk with rfl | rfl
    · rcases h with h|h
      · exact ⟨_,hx.trans (P.adj_nbr x false false).reachable,
          .inl fun p => by rw [IsometryEquiv.mul_apply,h,P.at_nbr,move_ff]⟩
      · exact ⟨_,hx.trans (P.adj_nbr x true true).reachable,.inr fun p => by
          rw [IsometryEquiv.mul_apply,h,P.at_nbr,move_tt,reflectIsometry_involutive]⟩
    · refine ⟨x,hx,?_⟩
      rcases h with h|h
      · exact .inr fun p => by rw [mirror_inv,IsometryEquiv.mul_apply,h]
      · exact .inl fun p => by rw [mirror_inv,IsometryEquiv.mul_apply,h,reflectIsometry_involutive]

private theorem difference (x : Coord n) (z : ℂ) :
    complexToPlane.symm (atPoint M x (complexToPlane z)) -
    complexToPlane.symm (atPoint M x (complexToPlane 0)) = rot n ^ x.2.val * z := by
  simp [atPoint]; ring

theorem faithful (h : ∀ p, atPoint M x p = atPoint M y p) (ho : Odd n) : x = y := by
  have he := difference (M := M) x 1
  rw [h,h,difference,mul_one,mul_one] at he
  have hp := rot_primitive (Nat.zero_le _ |>.trans_lt x.2.isLt) ho
  have hi := Fin.ext (hp.pow_inj x.2.isLt y.2.isLt he.symm)
  have h₀ := complexToPlane.injective (h (complexToPlane 0))
  simp only [hi, LinearIsometryEquiv.symm_apply_apply,add_right_inj] at h₀
  exact Prod.ext (sub_right_injective (mul_left_cancel₀ (pow_ne_zero _ (rot_ne _)) h₀)) hi

theorem not_mirror (x y : Coord n) (M : ℕ) :
    ¬ ∀ p, atPoint M x p = reflectIsometry (atPoint M y p) := by
  intro h
  have lin (z : ℂ) : rot n ^ x.2.val * z = conj (rot n ^ y.2.val * z) := by
    rw [← difference (M := M) x,← difference (M := M) y,h,h]
    simp only [atPoint,reflect_complex,LinearIsometryEquiv.symm_apply_apply,map_sub]
  have h₁ := lin 1
  simp only [mul_one] at h₁
  have hh := lin I
  rw [map_mul,← h₁,conj_I] at hh
  have he := mul_left_cancel₀ (pow_ne_zero _ (rot_ne _)) hh
  have := congrArg im he
  norm_num at this

variable {ι : Type*} {L : ι → Plane × Plane} {p : Plane}

theorem free (hp : Generic (motionGroup n M) L p)
    (hx : P.frame.X.Reachable P.origin x) (hy : P.frame.X.Reachable P.origin y) :
    (atPoint M x p = atPoint M y p ↔ x = y) ∧
    atPoint M x p ≠ reflectIsometry (atPoint M y p) := by
  obtain ⟨g,hg,eg⟩ := P.word hx
  obtain ⟨k,hk,ek⟩ := P.word hy
  rw [← eg,← ek]
  refine ⟨⟨fun e => faithful (M := M) (fun q => ?_) P.odd,
    fun e => by rw [eg,ek,e]⟩,fun h => not_mirror x y M (fun q => ?_)⟩
  · rw [← eg,← ek,hp.eq_of_apply_eq hg hk e]
  · have he := hp.eq_of_apply_eq hg ((motionGroup n M).mul_mem (reflect_mem _ _) hk) h
    rw [← eg,← ek,he,IsometryEquiv.mul_apply]

end OddFour.Parameters
