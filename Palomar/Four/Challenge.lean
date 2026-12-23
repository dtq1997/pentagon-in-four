module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.Combination

@[expose] public section

/-!
# Dissection of Regular Polygons into Four Congruent Parts

Every regular polygon can be divided into four congruent parts. Each part is a finite union of
polygons and may be disconnected or have holes. Reflections are allowed. The proof is
nonconstructive.
-/

noncomputable section
open Set

namespace OddFour

/-- The real Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The vertex of the unit regular n-gon at angle 2πi/n. -/
def vertex (n : ℕ) (i : Fin n) : Plane :=
  !₂[Real.cos (2 * Real.pi * (i.val : ℝ) / n),
     Real.sin (2 * Real.pi * (i.val : ℝ) / n)]

/-- The closed convex hull of all nth roots of unity in the Euclidean plane. -/
def polygon (n : ℕ) : Set Plane := convexHull ℝ (Set.range (vertex n))

/-- A nonempty finite union of closed convex polygons, each with nonempty interior. -/
def Polygonal (P : Set Plane) : Prop :=
  ∃ polys : List (List Plane), polys ≠ [] ∧
    (∀ poly ∈ polys, 3 ≤ poly.length ∧
      IsClosed (convexHull ℝ {p | p ∈ poly}) ∧
      (interior (convexHull ℝ {p | p ∈ poly})).Nonempty) ∧
    P = ⋃ poly ∈ polys, convexHull ℝ {p | p ∈ poly}

/-- The set P is polygonal. Its four images under the plane isometries f cover T exactly and
have pairwise disjoint interiors. Reflections are allowed, and each isometry moves all
components of P together. -/
def Dissects (T P : Set Plane) (f : Fin 4 → (Plane ≃ᵢ Plane)) : Prop :=
  Polygonal P ∧ (⋃ i, f i '' P) = T ∧
    Pairwise fun i j => Disjoint (interior (f i '' P)) (interior (f j '' P))

end OddFour

open OddFour

/-- Every regular n-gon (n ≥ 3) in the Euclidean plane can be divided into four congruent
parts. -/
theorem regularPolygon_four_congruent_dissection_of_similarity (n : ℕ) (hn : 3 ≤ n)
    (r : ℝ) (hr : 0 < r) (g : Plane ≃ᵢ Plane) :
    ∃ (P : Set Plane) (f : Fin 4 → (Plane ≃ᵢ Plane)),
      Dissects ((fun x => g (r • x)) '' polygon n) P f := by
  sorry
