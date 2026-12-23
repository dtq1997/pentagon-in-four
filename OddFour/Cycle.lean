module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Function.Iterate

@[expose] public section

/-! §4. Neighbours of a nonempty independent set on an odd cycle. -/
open Finset
namespace OddFour

theorem odd_cycle_neighbors {V : Type*} [DecidableEq V] [Fintype V] (σ : Equiv.Perm V)
    {m : ℕ} (hc : Fintype.card V = 2*m+1) (hσ : ∀ v, σ^[2*m+1] v = v)
    (S : Finset V) (hne : S.Nonempty) (hi : Disjoint S (S.map σ.toEmbedding)) :
    S.card ≤ m ∧ S.card + 1 ≤ (S.map σ.toEmbedding ∪ S.map σ.symm.toEmbedding).card := by
  constructor
  · have h := card_le_univ (S ∪ S.map σ.toEmbedding)
    rw [card_union_of_disjoint hi, card_map, hc] at h
    omega
  · by_contra! h
    have he : S.map σ.toEmbedding =
        S.map σ.toEmbedding ∪ S.map σ.symm.toEmbedding :=
      eq_of_subset_of_card_le subset_union_left (by rw [card_map]; omega)
    have step (v : V) (hv : v ∈ S) : σ (σ v) ∈ S := by
      have hh : σ v ∈ S.map σ.toEmbedding := mem_map.mpr ⟨v,hv,rfl⟩
      have hrev : S.map σ.symm.toEmbedding =
          S.map σ.toEmbedding ∪ S.map σ.symm.toEmbedding :=
        eq_of_subset_of_card_le subset_union_right (by rw [card_map]; omega)
      rw [he, ← hrev] at hh
      obtain ⟨w, hw, hwv⟩ := mem_map.mp hh
      change σ.symm w = σ v at hwv
      rw [← hwv, σ.apply_symm_apply]
      exact hw
    obtain ⟨v,hv⟩ := hne
    have hs (j : ℕ) : σ^[2*j] v ∈ S := by
      induction j with
      | zero => simpa using hv
      | succ j ih =>
        rw [show 2*j.succ = 2+2*j by omega, Function.iterate_add_apply]
        exact step _ ih
    have hf := hs (m+1)
    rw [show 2*(m+1) = 1+(2*m+1) by omega, Function.iterate_add_apply, hσ] at hf
    exact disjoint_left.mp hi hf (mem_map.mpr ⟨v,hv,rfl⟩)

end OddFour
