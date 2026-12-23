module

public import OddFour.Frame

@[expose] public section

/-! `finite.md`, lines 220–225. Apply the odd cycle estimate on each C row. -/
open SimpleGraph Finset Function
namespace OddFour.Frame
open Copies
variable {A : Type*} [AddCommGroup A] {n m : ℕ} (F : Frame A n)

omit [AddCommGroup A] in
private theorem fiber_count [DecidableEq A] (S : Set (A × Fin n)) (hs : S.Finite) (a : A)
    [DecidablePred (fun i => (a,i) ∈ S)] :
    (hs.toFinset.filter (fun x => x.1 = a)).card = (univ.filter fun i => (a,i) ∈ S).card := by
  symm
  apply card_bij (fun i _ => (a,i))
  · intro i hi
    simpa using (mem_filter.mp hi).2
  · intro i hi j hj e
    exact (Prod.mk.inj e).2
  · rintro ⟨b,i⟩ hi
    simp only [mem_filter,Set.Finite.mem_toFinset] at hi
    obtain ⟨hi,rfl⟩ := hi
    exact ⟨i,by simp [hi],rfl⟩

theorem gain (hn : n = 2*m+1) : Gain F.X m := by
  classical
  intro S T hs ht hi hN
  let L := (hs.toFinset ∪ ht.toFinset).image Prod.fst
  have count (U : Set (A × Fin n)) (hu : U.Finite) (h : hu.toFinset ⊆ hs.toFinset ∪ ht.toFinset) :
      U.ncard = ∑ a ∈ L, (univ.filter fun i => (a,i) ∈ U).card := by
    rw [Set.ncard_eq_toFinset_card _ hu, card_eq_sum_card_fiberwise
      (f := Prod.fst) (t := L) (s := hu.toFinset) (fun _ hx => mem_image_of_mem _ (h hx))]
    exact sum_congr rfl fun a _ => fiber_count U hu a
  rw [count S hs subset_union_left,count T ht subset_union_right,mul_sum,mul_sum]
  apply sum_le_sum
  intro a _
  let U := univ.filter (fun i => (a,i) ∈ S)
  let W := univ.filter (fun i => (a,i) ∈ T)
  let σ := finRotate n
  have adj (i : Fin n) : F.X.Adj (a,i) (a,σ i) := ⟨Or.inl rfl,false,by simp [row,shift]⟩
  by_cases he : U.Nonempty
  · have hind : Disjoint U (U.map σ.toEmbedding) := by
      apply Finset.disjoint_left.mpr
      intro i hii hh
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hh
      exact hi _ (mem_filter.mp hj).2 _ (mem_filter.mp hii).2 (adj j)
    have hc : Fintype.card (Fin n) = 2*m+1 := (Fintype.card_fin _).trans hn
    obtain ⟨hu,hw⟩ := odd_cycle_neighbors σ hc (by rw [← hn]; exact rotate_period) U he hind
    have sub : U.map σ.toEmbedding ∪ U.map σ.symm.toEmbedding ⊆ W := by
      intro i h
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases mem_union.mp h with h|h
      · obtain ⟨j,hj,rfl⟩ := mem_map.mp h
        exact hN _ (mem_filter.mp hj).2 (adj j)
      · obtain ⟨j,hj,rfl⟩ := mem_map.mp h
        have hh := adj (σ.symm j)
        rw [Equiv.apply_symm_apply] at hh
        exact hN _ (mem_filter.mp hj).2 hh.symm
    change (m+1)*U.card ≤ m*W.card
    calc
      _ = m*U.card + U.card := by rw [add_mul,one_mul]
      _ ≤ m*U.card + m := Nat.add_le_add_left hu _
      _ = m*(U.card+1) := by rw [mul_add,mul_one]
      _ ≤ _ := Nat.mul_le_mul_left m (hw.trans (card_le_card sub))
  · change (m+1)*U.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp he]

end OddFour.Frame
