module

public import Mathlib.Algebra.Module.NatInt
public import OddFour.Frame
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! `finite.md`, lines 162–166. The coefficient box has dimension n even
when there are additive relations among the offsets. -/
open SimpleGraph Set
namespace OddFour.Frame
open Copies
variable {A : Type*} [AddCommGroup A] {n : ℕ} (F : Frame A n)

def weight (v : Fin n → ℤ) := ∑ i, v i • F.e i

private theorem weight_step (v : Fin n → ℤ) (i j : Fin n) :
    F.weight (fun k => v k + (if i = k then 1 else 0) - (if j = k then 1 else 0)) =
    F.weight v + F.e i - F.e j := by
  simp [weight,sub_smul,add_smul,Finset.sum_sub_distrib,Finset.sum_add_distrib,ite_smul]

theorem coordinates {x y : A × Fin n} {t : ℕ} (hy : y ∈ disk F.X x t) :
    ∃ v : Fin n → ℤ, (∀ i, -(t : ℤ) ≤ v i ∧ v i ≤ (t : ℤ)) ∧ y.1 = x.1 + F.weight v := by
  induction t generalizing y with
  | zero =>
    simp only [disk_zero,mem_singleton_iff] at hy
    exact ⟨fun _ => 0,by intro i; dsimp; omega,by simp [weight,hy]⟩
  | succ t ih =>
    rcases back hy with h | ⟨z,hz,hzy⟩
    · exact ⟨fun _ => 0,by intro i; dsimp; omega,by simp [weight,h]⟩
    obtain ⟨v,hv,he⟩ := ih hz
    obtain ⟨b,hb⟩ := hzy.2
    cases b
    · simp [row,shift] at hb
      exact ⟨v,fun i => by have := hv i; omega, hb.symm.trans he⟩
    · simp [row,shift] at hb
      refine ⟨fun k => v k + (if z.2 = k then 1 else 0) - (if y.2 = k then 1 else 0),?_,?_⟩
      · intro k
        have := hv k
        dsimp only
        split_ifs <;> omega
      · rw [weight_step,← add_sub_assoc,← add_assoc,← he,hb,add_sub_cancel_right]

theorem size (x : A × Fin n) (t : ℕ) :
    (disk F.X x t).Finite ∧ (disk F.X x t).ncard ≤ n*(2*t+1)^n := by
  let f (p : Fin n × (Fin n → Fin (2*t+1))) : A × Fin n :=
    (x.1 + F.weight (fun i => ((p.2 i).val : ℤ) - t),p.1)
  have sub : disk F.X x t ⊆ range f := by
    intro y hy
    obtain ⟨v,hv,he⟩ := F.coordinates hy
    let g (i : Fin n) : Fin (2*t+1) := ⟨(v i + t).toNat,by have := hv i; omega⟩
    have hg : (fun i => ((g i).val : ℤ) - t) = v := by
      funext i
      dsimp [g]
      have := hv i
      omega
    exact ⟨(y.2,g),Prod.ext (by change x.1 + F.weight _ = y.1; rw [hg,← he]) rfl⟩
  refine ⟨(Set.finite_range _).subset sub,(ncard_le_ncard sub).trans ?_⟩
  rw [← Set.image_univ]
  refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
  simp [Set.ncard_univ,Nat.card_eq_fintype_card]

end OddFour.Frame
