module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import OddFour.Boundary

@[expose] public section

/-! The two growth inequalities in `finite.md`, lines 209–231. -/
open Set SimpleGraph Function
namespace OddFour.Copies.Barrier
variable {V I : Type*} {X E : SimpleGraph V} {A : Set E.Dart} (B : Barrier X A)
variable {m : ℕ} {S T : Set V}

/-- Neighbours of a singleton projection must have lost every copy. -/
theorem singleton_neighbors {d : B.cut} (hs : (B.region d).Subsingleton) :
    X.neighborSet d.val.snd ⊆ B.vacant := by
  intro y hy
  have he : X.Adj d.val.snd y := hy
  exact B.boundary _ _ _ (B.start d) he (fun h => he.ne (hs (B.start d) h))

/-- Count a finite family of different regions meeting the smaller ball `S`.
The large set `T` contains all the neighbours of `S`. -/
theorem two_counts [Finite I] (f : I ↪ B.cut) (hi : 2 ≤ Nat.card I)
    (hf : ∀ i, (f i).val.snd ∈ S) (ht : T.Finite)
    (hstep : ∀ x ∈ S, X.neighborSet x ⊆ T)
    (hfour : ∀ v, (X.neighborSet v).ncard = 4) (hs : Spreads X S)
    (h6 : Six X S T) (hg : Gain X m) :
    ∃ u v : ℕ, u + v = Nat.card I ∧ 2*u + 3*v ≤ 2*(T ∩ B.vacant).ncard ∧
      (m+1)*u ≤ m*(T ∩ B.vacant).ncard := by
  classical
  let _ := Fintype.ofFinite I
  let single (i : I) := (B.region (f i)).Subsingleton
  let U := Finset.univ.filter single
  let W := Finset.univ.filter (fun i => ¬ single i)
  have hT := ht.inter_of_left B.vacant
  have hcard : U.card + W.card = Nat.card I := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact Finset.card_filter_add_card_filter_not single
  refine ⟨U.card,W.card,hcard,?_,?_⟩
  · have hcap := capacity (X := X) (fun i => B.region (f i))
      (fun _ _ h => B.apart _ _ (f.injective.ne h)) hT hfour
    have low : (∑ i, if single i then 4 else 6) ≤
        ∑ i, (exits X (B.region (f i)) (T ∩ B.vacant)).ncard := by
      apply Finset.sum_le_sum
      intro i _
      rw [B.restrict_exits]
      split
      · rename_i h
        exact B.four_exits hfour _ (hstep _ (hf i)) h
      · rename_i h
        have hnt : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by rwa [← Nat.card_eq_fintype_card])
        obtain ⟨j,hj⟩ := exists_ne i
        exact B.six_exits hfour hs h6 (f.injective.ne hj.symm) (hf i) (hf j)
          (by by_contra he; exact h (not_nontrivial_iff.mp he))
    have hh : U.card*4 + W.card*6 ≤ 4*(T ∩ B.vacant).ncard := by
      simpa only [Finset.sum_ite,Finset.sum_const,smul_eq_mul,U,W] using low.trans hcap
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    simpa only [Nat.mul_add,← Nat.mul_assoc,show 2*2 = 4 from rfl,show 2*3 = 6 from rfl,
      Nat.mul_comm 4 U.card,Nat.mul_comm 6 W.card] using hh
  · let g (i : U) := (f i.val).val.snd
    have hinj : Injective g := by
      intro i j he
      by_contra h
      have hn := f.injective.ne (show i.val ≠ j.val from fun e => h (Subtype.ext e))
      have h₁ : g i ∈ B.region (f i.val) := B.start _
      rw [he] at h₁
      exact Set.disjoint_left.mp (B.apart _ _ hn) h₁ (B.start _)
    have hN : ∀ x ∈ range g, X.neighborSet x ⊆ T ∩ B.vacant := by
      rintro _ ⟨i,rfl⟩
      exact subset_inter (hstep _ (hf i.val))
        (B.singleton_neighbors (Finset.mem_filter.mp i.prop).2)
    have hind : ∀ x ∈ range g, ∀ y ∈ range g, ¬ X.Adj x y := by
      rintro x hx _ ⟨i,rfl⟩ he
      exact B.not_vacant (f i.val) (hN x hx he).2
    have h := hg _ _ (Set.finite_range g) hT hind hN
    rw [ncard_range_of_injective hinj] at h
    simpa using h

/-- Pick one deleted *retained* copy for each vacant vertex, then append
both original deletions. No positivity on the boundary is needed. -/
theorem select {x : V} (hax : ∀ d ∈ A, d.fst = x) (hx : x ∈ S)
    (hpos : ∀ y ∈ S, ∃ d : E.Dart, d.fst = y ∧ d ∉ A) :
    ∃ f : (↥(S ∩ B.vacant) ⊕ ↥A) ↪ B.cut, ∀ i, (f i).val.fst ∈ S := by
  let W := S ∩ B.vacant
  choose a ha hn using fun y : W => hpos y.val y.prop.1
  let g (y : W) : B.cut := ⟨a y, y.prop.2 _ (ha y)⟩
  let k (d : A) : B.cut := ⟨d.val, B.contains d.prop⟩
  have hg : Injective g := by
    intro y z e
    exact Subtype.ext ((ha y).symm.trans ((congrArg (fun d : B.cut => d.val.fst) e).trans (ha z)))
  have hk : Injective k := fun _ _ e => Subtype.ext (congrArg (fun d : B.cut => d.val) e)
  have hd (y : W) (d : A) : g y ≠ k d := by
    intro e
    have eq : a y = d.val := congrArg Subtype.val e
    exact hn y (eq.symm ▸ d.prop)
  refine ⟨⟨Sum.elim g k,hg.sumElim hk hd⟩,?_⟩
  · rintro (y|d)
    · change (a y).fst ∈ S
      rw [ha]
      exact y.prop.1
    · change d.val.fst ∈ S
      rw [hax _ d.prop]
      exact hx

end OddFour.Copies.Barrier
