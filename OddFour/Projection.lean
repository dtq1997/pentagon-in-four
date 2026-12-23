module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import OddFour.CopyCut

@[expose] public section

/-! `finite.md`, lines 188–198. Project a perfect matching on copies,
discarding loops and reducing parallel edges modulo two. -/

open SimpleGraph Set Function
namespace OddFour.Copies
variable {V D : Type*} [Finite D]

/-- Counting only odd fibres loses an even number of elements. -/
private theorem count_odd (s : Set D) (f : D → V) :
    ∃ k : ℕ, s.ncard = {y | Odd {a ∈ s | f a = y}.ncard}.ncard + 2*k := by
  classical
  let S := (s.toFinite).toFinset
  let T := S.image f
  let m (y : V) := (S.filter (fun a => f a = y)).card
  have hm (y : V) : m y = {a ∈ s | f a = y}.ncard := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    apply congrArg Finset.card
    ext
    simp [S]
  have ht : {y | Odd {a ∈ s | f a = y}.ncard} = ↑(T.filter fun y => Odd (m y)) := by
    ext y
    simp only [Finset.mem_coe, Finset.mem_filter, mem_ofPred_eq, hm]
    refine ⟨fun ho => ⟨?_,ho⟩,And.right⟩
    obtain ⟨a,ha,hay⟩ := Set.nonempty_of_ncard_ne_zero ho.pos.ne'
    exact Finset.mem_image.mpr ⟨a,by simpa [S] using ha,hay⟩
  have hs : s.ncard = ∑ y ∈ T, m y := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    exact Finset.card_eq_sum_card_fiberwise (f := f) fun a ha => Finset.mem_image_of_mem f ha
  refine ⟨∑ y ∈ T, m y / 2, ?_⟩
  rw [ht, Set.ncard_coe_finset, hs, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  simp only [Nat.odd_iff]
  split <;> omega

/-- The projected graph is simple, uses only allowed edges, and has the
prescribed degree modulo two without exceeding the supply of copies. -/
theorem project (X : SimpleGraph V) (π : D → V) {p : D → D}
    (hp : Involutive p) (hne : ∀ d, p d ≠ d)
    (hall : ∀ d, π d = π (p d) ∨ X.Adj (π d) (π (p d))) :
    ∃ F : SimpleGraph V, F ≤ X ∧ F.support ⊆ range π ∧
      ∀ x, ∃ k : ℕ, {d | π d = x}.ncard = (F.neighborSet x).ncard + 2*k := by
  let s (x y : V) := {d : D | π d = x ∧ π (p d) = y}
  have hd (x : V) : ¬ Odd (s x x).ncard := by
    apply Nat.not_odd_iff_even.mpr
    exact even_of_closed hp hne (fun d h => ⟨h.2,by rw [hp]; exact h.1⟩)
  have hs (x y : V) : p '' s x y = s y x := by
    ext d
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨ha.2,by rw [hp]; exact ha.1⟩
    · intro h
      exact ⟨p d,⟨h.2,by rw [hp]; exact h.1⟩,hp d⟩
  let F : SimpleGraph V := {
    Adj := fun x y => Odd (s x y).ncard
    symm := ⟨fun x y h => by rw [← hs x y,ncard_image_of_injective _ hp.injective]; exact h⟩
    loopless := ⟨hd⟩ }
  have edge {x y : V} (h : F.Adj x y) : ∃ d, π d = x ∧ π (p d) = y :=
    Set.nonempty_of_ncard_ne_zero (s := s x y) (Odd.pos h).ne'
  refine ⟨F,?_,?_,fun x => count_odd {d | π d = x} (π ∘ p)⟩
  · intro x y h
    obtain ⟨d,rfl,rfl⟩ := edge h
    exact (hall d).resolve_left h.ne
  · rintro x ⟨y,h⟩
    obtain ⟨d,hx,_⟩ := edge h
    exact ⟨d,hx⟩

end OddFour.Copies
