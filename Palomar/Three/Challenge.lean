module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.Combination

@[expose] public section

/-!
# Dissection of Regular Polygons into Three Congruent Parts

A regular n-gon (n ≥ 3) can be divided into three congruent parts if and only if n = 4 or 3
divides n. Each part is the image under one plane isometry of a fixed nonempty finite union of
closed convex polygons with nonempty interior. The parts have union equal to the polygon and
pairwise disjoint interiors, with reflections, disconnected parts, and shared boundaries
allowed.
-/

noncomputable section
open Set

namespace OddFour

/-- The two-dimensional real Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The ith nth root of unity in real coordinates, starting with (1, 0) at i = 0. -/
def vertex (n : ℕ) (i : Fin n) : Plane :=
  !₂[Real.cos (2 * Real.pi * (i.val : ℝ) / n),
     Real.sin (2 * Real.pi * (i.val : ℝ) / n)]

/-- The closed convex hull of all nth roots of unity in the Euclidean plane. -/
def polygon (n : ℕ) : Set Plane := convexHull ℝ (Set.range (vertex n))

/-- Whether a planar set is a nonempty finite union of closed convex polygons with nonempty
interior. -/
def Polygonal (P : Set Plane) : Prop :=
  ∃ polys : List (List Plane), polys ≠ [] ∧
    (∀ poly ∈ polys, 3 ≤ poly.length ∧
      IsClosed (convexHull ℝ {p | p ∈ poly}) ∧
      (interior (convexHull ℝ {p | p ∈ poly})).Nonempty) ∧
    P = ⋃ poly ∈ polys, convexHull ℝ {p | p ∈ poly}

end OddFour

open OddFour

namespace RegularPolygon

/-- Whether a planar set is the union of a given number of isometric copies of one polygonal
set with pairwise disjoint interiors. -/
def CanDivide (P : Set Plane) (k : ℕ) : Prop :=
  ∃ (Q : Set Plane) (g : Fin k → (Plane ≃ᵢ Plane)),
    Polygonal Q ∧ (⋃ i, g i '' Q) = P ∧
    Pairwise fun i j => Disjoint (interior (g i '' Q)) (interior (g j '' Q))

end RegularPolygon

open RegularPolygon

/-- A regular n-gon (n ≥ 3) of positive circumradius r and placement given by a plane isometry
g can be divided into three congruent parts if and only if n = 4 or 3 divides n. -/
theorem regularPolygon_three_congruent_dissection_iff_of_similarity
    (n : ℕ) (hn : 3 ≤ n) (r : ℝ) (hr : 0 < r) (g : Plane ≃ᵢ Plane) :
    CanDivide ((fun x => g (r • x)) '' polygon n) 3 ↔ n = 4 ∨ 3 ∣ n := by
  sorry
