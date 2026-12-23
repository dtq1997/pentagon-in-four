module

public import OddFour.Copies

@[expose] public section

/-! The finite copy alternative in the original vertex set. -/
open Set SimpleGraph
namespace OddFour.Copies
variable {V : Type*} {X E : SimpleGraph V} {A : Set E.Dart} {x : V}

/-- A finite internal edge set needs only a finite supply of darts, not a
finite ambient graph. -/
theorem finite_darts {S : Set V} (hS : S.Finite) (hs : E.support ⊆ S) : Finite E.Dart := by
  let _ := hS.to_subtype
  let f (d : E.Dart) : S × S := (⟨d.fst,hs d.adj.mem_support_left⟩,
    ⟨d.snd,hs d.adj.mem_support_right⟩)
  exact Finite.of_injective f fun a b h => Dart.ext _ _ (Prod.ext
    (congrArg (fun p : S × S => p.1.val) h) (congrArg (fun p : S × S => p.2.val) h))

theorem supply (E : SimpleGraph V) (x : V) :
    {d : E.Dart | d.fst = x}.ncard = (E.neighborSet x).ncard := by
  let e : {d : E.Dart // d.fst = x} ≃ E.neighborSet x := {
    toFun := fun d => ⟨d.val.snd, Eq.mp (congrArg (fun z => E.Adj z d.val.snd) d.prop) d.val.adj⟩
    invFun := fun y => ⟨⟨(x,y.val),y.prop⟩,rfl⟩
    left_inv := fun d => Subtype.ext (Dart.ext _ _ (Prod.ext d.prop.symm rfl))
    right_inv := fun _ => rfl }
  exact Nat.card_congr e

variable [Finite E.Dart]

theorem remaining [DecidableEq V] (hA : A.ncard = 2) (hx : ∀ d ∈ A, d.fst = x) (y : V) :
    (E.neighborSet y).ncard = {d : ↑(Aᶜ) | d.val.fst = y}.ncard +
      (if y = x then 2 else 0) := by
  classical
  let S := {d : E.Dart | d.fst = y}
  have he : Subtype.val '' {d : ↑(Aᶜ) | d.val.fst = y} = S \ A := by
    ext d
    exact ⟨by rintro ⟨a,ha,rfl⟩; exact ⟨ha,a.prop⟩,fun h => ⟨⟨d,h.2⟩,h.1,rfl⟩⟩
  have hi : (S ∩ A).ncard = if y = x then 2 else 0 := by
    split
    · rename_i e
      rw [inter_eq_self_of_subset_right (show A ⊆ S from fun d hd => (hx d hd).trans e.symm),hA]
    · rename_i e
      rw [disjoint_iff_inter_eq_empty.mp (Set.disjoint_left.mpr
        (show ∀ ⦃d⦄, d ∈ S → d ∈ A → False from fun d hs ha => e (Eq.trans hs.symm (hx d ha)))),
        ncard_empty]
  rw [← supply, ← ncard_image_of_injective _ (Subtype.val_injective (p := fun d => d ∈ Aᶜ)),
    he, ← hi, Nat.add_comm, ncard_inter_add_ncard_sdiff_eq_ncard]

/-- Lower the central degree, or obtain the separated projections needed in
`finite.md` lines 202–231. At this stage `E` contains just the internal edges. -/
theorem reduce_or_barrier (hEX : E ≤ X) (hx : (E.neighborSet x).ncard = 3) :
    (∃ F : SimpleGraph V, F ≤ X ∧ F.support ⊆ E.support ∧ (F.neighborSet x).ncard = 1 ∧
      ∀ y, ∃ k : ℕ, (E.neighborSet y).ncard = (F.neighborSet y).ncard + 2*k) ∨
    ∃ A : Set E.Dart, A.ncard = 2 ∧ (∀ d ∈ A, d.fst = x) ∧ Nonempty (Barrier X A) := by
  classical
  obtain ⟨A,ha,hA⟩ := Set.exists_subset_card_eq (s := {d : E.Dart | d.fst = x})
    (show 2 ≤ _ by rw [supply,hx]; decide)
  have hax : ∀ d ∈ A, d.fst = x := fun _ hd => ha hd
  by_cases h : ∃ M : (graph X A).Subgraph, M.IsPerfectMatching
  · obtain ⟨F,hF,hs,hk⟩ := project_graph h
    refine Or.inl ⟨F,hF,hs,?_,?_⟩
    · obtain ⟨k,hk⟩ := hk x
      have hrem := remaining hA hax x
      simp only [↓reduceIte] at hrem
      omega
    · intro y
      obtain ⟨k,hk⟩ := hk y
      rw [remaining hA hax y,hk]
      split
      · exact ⟨k+1, by omega⟩
      · exact ⟨k, by omega⟩
  exact Or.inr ⟨A,hA,hax,barrier_of_failure hEX hA h⟩

end OddFour.Copies
