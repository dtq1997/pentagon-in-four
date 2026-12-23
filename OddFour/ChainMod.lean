module

public import OddFour.Defect
public import OddFour.Folder

@[expose] public section

/-! Add the edge sources of bounded paths modulo two. The boundary of each
chain is counted on the mirror quotient; a mirror step contributes zero. -/
noncomputable section
open Complex Filter Set Pentagon
open scoped ComplexConjugate Classical
namespace OddFour
variable {n M : ℕ} {C : ℝ} {p : ℂ → Prop} {u v : ℂ → ZMod 2} {g h : Rigid}

def sym (u : ℂ → ZMod 2) (z : ℂ) := u z + u (conj z)

def push (p : ℂ → Prop) (g : Rigid) (z : ℂ) := bit (p (act g⁻¹ z))

def BoundaryMod (n M : ℕ) (C : ℝ) (u : ℂ → ZMod 2) : Prop :=
  ∃ E : Set ℂ, Rule (· ∈ E) ∧ (∀ z ∈ E, scaleNorm M z ≤ C) ∧
    ∀ᶠ z in clean n M, sym (ends n M E) z = sym u z

def toggle (E F : Set ℂ) := {z | ¬(z ∈ E ↔ z ∈ F)}

theorem Rule.toggle {E F : Set ℂ} (he : Rule (· ∈ E)) (hf : Rule (· ∈ F)) :
    Rule (· ∈ OddFour.toggle E F) :=
  (he.iff hf).neg

theorem ink_toggle (E F : Set ℂ) (z : ℂ) : ink (toggle E F) z = ink E z + ink F z := by
  by_cases he : z ∈ E <;> by_cases hf : z ∈ F <;>
    simp only [ink,mem_ofPred_eq,toggle,he,hf,iff_self,not_true_eq_false,true_iff,iff_true,
      not_false_eq_true,bit_false,bit_true,add_zero,zero_add,CharTwo.add_self_eq_zero]

theorem ends_toggle (n M : ℕ) (E F : Set ℂ) : ends n M (toggle E F) = ends n M E + ends n M F := by
  funext z; simp only [ends,Pi.add_apply,ink_toggle]; exact add_add_add_comm _ _ _ _

theorem sym_add (u v : ℂ → ZMod 2) (z : ℂ) : sym (u+v) z = sym u z + sym v z :=
  add_add_add_comm _ _ _ _

namespace BoundaryMod

theorem zero : BoundaryMod n M C 0 := by
  refine ⟨∅,Rule.const False,by simp,Eventually.of_forall fun z => ?_⟩
  simp [sym,ends,ink]

theorem congr (hu : BoundaryMod n M C u) (he : u =ᶠ[clean n M] v) : BoundaryMod n M C v := by
  obtain ⟨E,hr,hb,h⟩ := hu
  refine ⟨E,hr,hb,?_⟩
  filter_upwards [h,he,clean_conj.eventually he] with z hz e f
  rw [hz,sym,sym,e,f]

theorem add (hu : BoundaryMod n M C u) (hv : BoundaryMod n M C v) : BoundaryMod n M C (u+v) := by
  obtain ⟨E,hr,hb,h⟩ := hu
  obtain ⟨F,hs,hc,k⟩ := hv
  refine ⟨_,hr.toggle hs,?_,?_⟩
  · intro z he
    by_cases hz : z ∈ E
    · exact hb z hz
    exact hc z (by by_contra hn; exact he (iff_of_false hz hn))
  filter_upwards [h,k] with z he hf
  rw [ends_toggle,sym_add,sym_add,he,hf]

theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ZMod 2} (hf : ∀ i, BoundaryMod n M C (f i)) :
    BoundaryMod n M C (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (hf i).add ih
end BoundaryMod

theorem Route.boundary {B : ℝ} (r : Route n M C g h) (hp : Rule p)
    (hb : ∀ z, p z → scaleNorm M z ≤ B) : BoundaryMod n M (C+B) (push p g + push p h) := by
  induction r with
  | refl k =>
    apply BoundaryMod.zero.congr
    exact Eventually.of_forall fun _ => (CharTwo.add_self_eq_zero _).symm
  | @turnStep k hk hh =>
    let E := {z | p (act k⁻¹ z)}
    refine ⟨E,hp.comp (act_flat (Subgroup.inv_mem _ hk)),?_,Eventually.of_forall fun z => ?_⟩
    · intro z hz
      have ht := (scale_act (M := M) k (act k⁻¹ z)).trans (add_le_add hh (hb _ hz))
      rwa [act_inv'] at ht
    have he : ends n M E = push p k + push p (turn n M * k) := by
      funext w
      simp only [ends,ink,E,mem_ofPred_eq,Pi.add_apply,push,mul_inv_rev,act_mul,act_inv_turn]
    rw [he]
  | @mirror k hk =>
    refine ⟨∅,Rule.const False,by simp,Eventually.of_forall fun z => ?_⟩
    simp only [sym,ends,ink,notMem_empty,bit_false,zero_add,Pi.add_apply,push,mul_inv_rev,
      Parameters.mirror_inv,act_mul,act_star,starRingEnd_self_apply]
    rw [add_comm (bit (p (act k⁻¹ (conj z)))) _,CharTwo.add_self_eq_zero]
  | symm _ ih => rw [add_comm (push p _)]; exact ih
  | trans _ _ ih jk =>
    apply (ih.add jk).congr
    exact Eventually.of_forall fun z => by
      simp only [Pi.add_apply,← add_assoc,cancel_bit]
end OddFour
