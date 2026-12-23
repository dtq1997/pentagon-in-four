module

public import OddFour.Upper

@[expose] public section

/-! `finite.md` lines 111–114. Add the endpoints of the outer matching and
of the sector pairs. Transport both endpoints to the upper half-plane. -/
noncomputable section
open Complex Filter Pentagon Set
open scoped ComplexConjugate Classical
namespace OddFour
variable {n M : ℕ} {E F : Set ℂ}

def ink (E : Set ℂ) (z : ℂ) := bit (z ∈ E)

def ends (n M : ℕ) (E : Set ℂ) (z : ℂ) := ink E z + ink E (back n M z)

theorem ink_cast (E : Set ℂ) (z : ℂ) : (hit E z : ZMod 2) = ink E z := by
  simp [hit,ink,bit,apply_ite]

theorem count_mod (n M : ℕ) (E : Set ℂ) (z : ℂ) :
    (preimageCount n M (planar E) (complexToPlane z) : ZMod 2) = ends n M E z + ends n M E (conj z) := by
  simp only [count_planar,Nat.cast_add,ink_cast,ends]

theorem count_star (n M : ℕ) (E : Set ℂ) (z : ℂ) :
    preimageCount n M (planar E) (complexToPlane (conj z)) =
    preimageCount n M (planar E) (complexToPlane z) := by
  rw [← reflect_complex,preimageCount_reflect]

theorem hit_le_one (E : Set ℂ) (z : ℂ) : hit E z ≤ 1 := by unfold hit; split <;> simp

theorem hit_pos {z : ℂ} : 0 < hit E z ↔ z ∈ E := by unfold hit; split <;> simp [*]

namespace Parameters
variable (P : Parameters n M)
include P

theorem negative_paired {p : ℂ → Prop} (hr : Rule p) (hb : ∀ z : ℂ, z.im ≠ 0 → p z → z ∈ body n) :
    Paired n M (fun z => bit (z.im < 0 ∧ p z) + bit (0 < z.im ∧ p (conj z))) := by
  have ht : Rule (fun z : ℂ => z.im < 0 ∧ p z) :=
    (((Rule.le (.const 0) Form.im).neg).congr fun _ => not_le).both hr
  have hg := reflect_mem n M
  have hh : ∀ᶠ z in clean n M, (z.im < 0 ∧ p z) ∨ ((conj z).im < 0 ∧ p (conj z)) → z ∈ body n := by
    refine Eventually.of_forall fun z h => ?_
    rcases h with h|h
    · exact hb z h.1.ne h.2
    · exact conj_mem_body.mp (hb _ h.1.ne h.2)
  simpa only [conj_im,neg_lt_zero] using Paired.patch P ht ⟨_,hg,act_star⟩ hh

theorem paired_defect (hM : n ∣ M) (hr : Rule (· ∈ E)) (hf : ∀ z ∈ F, 0 < z.im)
    (hc : ∀ z : ℂ, 0 < z.im →
      preimageCount n M (planar E) (complexToPlane z) + hit F z = hit (body n) z) :
    Paired n M (ink F) := by
  have hb (z : ℂ) (hz : z.im ≠ 0) (he : z ∈ E ∨ back n M z ∈ E) : z ∈ body n := by
    have hp : 0 < preimageCount n M (planar E) (complexToPlane z) := by
      rw [count_planar]
      rcases he with h|h <;> have := hit_pos.mpr h <;> omega
    rcases hz.lt_or_gt with h|h
    · rw [← count_star] at hp
      exact conj_mem_body.mp (hit_pos.mp (by rw [← hc _ (by simpa)]; omega))
    exact hit_pos.mp (by rw [← hc z h]; omega)
  have he : Paired n M (ends n M E) := by
    have h : ∀ᶠ z in clean n M, z ∈ E ∨ back n M z ∈ E → z ∈ body n := by
      filter_upwards [clean_im] with z hz using hb z hz
    exact Paired.patch P hr ⟨_,(motionGroup n M).inv_mem (turn_mem n M),act_inv_turn⟩ h
  have h₁ := P.negative_paired hr (fun z hz h => hb z hz (.inl h))
  have h₂ := P.negative_paired (hr.comp (flat_back n M)) (fun z hz h => hb z hz (.inr h))
  apply ((P.upper_paired hM).add (he.add (h₁.add h₂))).congr
  filter_upwards [clean_im] with z hz
  simp only [Pi.add_apply]
  rcases hz.lt_or_gt with h|h
  · have hx : z ∉ F := fun hz => h.not_ge (hf z hz).le
    simp only [h,h.asymm,false_and,true_and,and_false,bit_false,add_zero,zero_add,ink,hx]
    exact CharTwo.add_self_eq_zero _
  · have ht := congrArg (Nat.cast : ℕ → ZMod 2) (hc z h)
    rw [Nat.cast_add,count_mod,ink_cast,ink_cast] at ht
    simp only [h,h.asymm,false_and,true_and,and_true,bit_false,zero_add]
    change ink (body n) z + (ends n M E z + ends n M E (conj z)) = ink F z
    rw [← ht,add_comm (_ + _) (ink F z),cancel_bit]
end Parameters
end OddFour
