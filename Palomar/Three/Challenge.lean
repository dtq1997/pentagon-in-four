module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.Combination

@[expose] public section

/-!
# Dissection of Regular Polygons into Three Congruent Parts

A regular n-gon can be divided into three congruent parts if and only if n = 4 or 3 divides n.
Each part is a finite union of polygons and may be disconnected or have holes. Reflections are
allowed.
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

end OddFour

open OddFour

namespace RegularPolygon

/-- Some polygonal set has k images under plane isometries that cover P exactly and have
pairwise disjoint interiors. Reflections are allowed, and each isometry moves all
components together. -/
def CanDivide (P : Set Plane) (k : ℕ) : Prop :=
  ∃ (Q : Set Plane) (g : Fin k → (Plane ≃ᵢ Plane)),
    Polygonal Q ∧ (⋃ i, g i '' Q) = P ∧
    Pairwise fun i j => Disjoint (interior (g i '' Q)) (interior (g j '' Q))

end RegularPolygon

open RegularPolygon

/-- Every regular n-gon (n ≥ 3) in the Euclidean plane can be divided into three congruent
parts if and only if n = 4 or 3 divides n. -/
theorem regularPolygon_three_congruent_dissection_iff_of_similarity
    (n : ℕ) (hn : 3 ≤ n) (r : ℝ) (hr : 0 < r) (g : Plane ≃ᵢ Plane) :
    CanDivide ((fun x => g (r • x)) '' polygon n) 3 ↔ n = 4 ∨ 3 ∣ n := by
  sorry
