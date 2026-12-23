module

public import RegThree
public import RegularPolygon.Square
public import RegularPolygon.ThirdTurn
public import RegularPolygon.Similarity

@[expose] public section

/-!
# When can a regular polygon be divided into three congruent parts?

The polygon is the closed convex hull of the nth roots of unity.
The prototype Q is a finite union of closed convex polygons, each with
nonempty interior. Each isometry moves all of Q at once, possibly reflecting it.
-/

open OddFour RegularPolygon

/-- A regular n-gon admits a trisection precisely when n = 4 or 3 divides n. -/
theorem regularPolygon_three_congruent_dissection_iff (n : ℕ) (hn : 3 ≤ n) :
    (∃ (Q : Set Plane) (g : Fin 3 → (Plane ≃ᵢ Plane)),
      Polygonal Q ∧ (⋃ i, g i '' Q) = polygon n ∧
      Pairwise fun i j => Disjoint (interior (g i '' Q)) (interior (g j '' Q))) ↔
    n = 4 ∨ 3 ∣ n := by
  constructor
  · exact RegThree.necessary n hn
  · rintro (rfl | hd)
    · exact Square.dissect
    · exact ThirdTurn.dissect hn hd

/-- The same criterion holds at any positive scale and in any position. -/
theorem regularPolygon_three_congruent_dissection_iff_of_similarity
    (n : ℕ) (hn : 3 ≤ n) (r : ℝ) (hr : 0 < r) (g : Plane ≃ᵢ Plane) :
    CanDivide ((fun x => g (r • x)) '' polygon n) 3 ↔ n = 4 ∨ 3 ∣ n :=
  (canDivide_similarity_iff r hr g).trans (regularPolygon_three_congruent_dissection_iff n hn)
