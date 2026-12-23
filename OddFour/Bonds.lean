module

public import OddFour.Clean
public import OddFour.Lattice

@[expose] public section

/-! Finite sums of matched endpoints, with multiplicity in ℤ/2. A matching
pair is recorded through the inverse image of its first patch. All generators
use actual elements of the motion group. -/
noncomputable section
open Complex Filter Pentagon Set
open scoped ComplexConjugate Classical
namespace OddFour
variable {n M : ℕ}

abbrev Rigid := Plane ≃ᵢ Plane

def act (g : Rigid) (z : ℂ) := complexToPlane.symm (g (complexToPlane z))

@[simp] theorem act_one (z : ℂ) : act 1 z = z := by simp [act]
@[simp] theorem act_turn (z : ℂ) : act (turn n M) z = go n M z := by
  simp [act,turn_complex,go]
@[simp] theorem act_inv_turn (z : ℂ) : act (turn n M)⁻¹ z = back n M z := by
  simp [act,turn_back]
@[simp] theorem act_star (z : ℂ) : act reflectIsometry z = conj z := by
  simp [act,reflect_complex]

theorem act_mul (g h : Rigid) (z : ℂ) : act (g*h) z = act g (act h z) := by
  simp only [act,IsometryEquiv.mul_apply,LinearIsometryEquiv.apply_symm_apply]
@[simp] theorem act_inv (g : Rigid) (z : ℂ) : act g⁻¹ (act g z) = z := by rw [← act_mul,inv_mul_cancel,act_one]
@[simp] theorem act_inv' (g : Rigid) (z : ℂ) : act g (act g⁻¹ z) = z := by rw [← act_mul,mul_inv_cancel,act_one]

theorem act_clean {g : Rigid} (hg : g ∈ motionGroup n M) : Tendsto (act g) (clean n M) (clean n M) :=
  clean_map hg (fun z => by simp [act])

theorem act_flat {g : Rigid} (hg : g ∈ motionGroup n M) : Flat (act g) := by
  induction hg using Subgroup.closure_induction_left with
  | one => simpa [Flat] using Flat.id
  | mul_left k hk u _ ih =>
    rcases hk with rfl | rfl
    · simpa only [Flat,act_mul,act_turn] using (flat_go n M).comp ih
    · simpa only [Flat,act_mul,act_star] using Flat.star.comp ih
  | inv_mul_cancel k hk u _ ih =>
    rcases hk with rfl | rfl
    · simpa only [Flat,act_mul,act_inv_turn] using (flat_back n M).comp ih
    · have h : reflectIsometry⁻¹ = reflectIsometry := inv_eq_of_mul_eq_one_right
        (IsometryEquiv.ext reflectIsometry_involutive)
      simpa only [Flat,h,act_mul,act_star] using Flat.star.comp ih

theorem shifts.act_eq {a : ℂ} (ha : a ∈ shifts n M) :
    ∃ g ∈ motionGroup n M, ∀ z, act g z = z+a := by
  obtain ⟨g,hg,h⟩ := ha
  exact ⟨g,hg,fun z => by simp [act,h]⟩

def bit (p : Prop) : ZMod 2 := if p then 1 else 0

@[simp] theorem bit_true : bit True = 1 := by simp [bit]
@[simp] theorem bit_false : bit False = 0 := by simp [bit]

theorem cancel_bit (u v : ZMod 2) : u + v + v = u := by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]

inductive Paired (n M : ℕ) : (ℂ → ZMod 2) → Prop
  | zero : Paired n M 0
  | add {u v} (hu : Paired n M u) (hv : Paired n M v) : Paired n M (u + v)
  | congr {u v} (hu : Paired n M u) (h : u =ᶠ[clean n M] v) : Paired n M v
  | pair {p : ℂ → Prop} {g : Rigid} (hp : Rule p) (hg : g ∈ motionGroup n M)
      (hb : ∀ z, p z → z ∈ body n ∧ act g⁻¹ z ∈ body n) :
      Paired n M (fun z => bit (p z) + bit (p (act g z)))

namespace Paired

theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ZMod 2} (hf : ∀ i, Paired n M (f i)) :
    Paired n M (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (zero : Paired n M 0)
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (hf i).add ih

theorem patch (P : Parameters n M) {p : ℂ → Prop} {u : ℂ → ℂ} (hp : Rule p)
    (hu : ∃ g ∈ motionGroup n M, ∀ z, act g z = u z)
    (hb : ∀ᶠ z in clean n M, p z ∨ p (u z) → z ∈ body n) :
    Paired n M (fun z => bit (p z) + bit (p (u z))) := by
  obtain ⟨g,hg,rfl⟩ := (show ∃ g ∈ motionGroup n M, act g = u by
    obtain ⟨g,hg,h⟩ := hu; exact ⟨g,hg,funext h⟩)
  have hi := (motionGroup n M).inv_mem hg
  have hr := hp.both (P.body_rule.both (P.body_rule.comp (act_flat hi)))
  have ht : ∀ᶠ z in clean n M, p z ∧ z ∈ body n ∧ act g⁻¹ z ∈ body n ↔ p z := by
    filter_upwards [hb,(act_clean hi).eventually hb] with z h k
    exact ⟨And.left,fun hz => ⟨hz,h (.inl hz),k (.inr (by rwa [act_inv']))⟩⟩
  apply (pair hr hg (fun _ h => h.2)).congr
  filter_upwards [ht,(act_clean hg).eventually ht] with z h k
  simp only [h,k]
end Paired
end OddFour
