module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.Combination

@[expose] public section

/-!
# Dissection of Regular Polygons into Four Congruent Parts

Every regular polygon can be divided into four congruent parts. Each part is the image under
one plane isometry of a fixed nonempty finite union of closed convex polygons with nonempty
interior. The parts have union equal to the polygon and pairwise disjoint interiors, with
reflections, disconnected parts, and shared boundaries allowed. The proof is nonconstructive.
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

/-- Whether four given plane isometries map one polygonal set onto parts with pairwise
disjoint interiors whose union is the target set. -/
def Dissects (T P : Set Plane) (f : Fin 4 → (Plane ≃ᵢ Plane)) : Prop :=
  Polygonal P ∧ (⋃ i, f i '' P) = T ∧
    Pairwise fun i j => Disjoint (interior (f i '' P)) (interior (f j '' P))

end OddFour

open OddFour

/-- A regular n-gon (n ≥ 3) of positive circumradius r and placement given by a plane isometry
g can be divided into four congruent parts. -/
theorem regularPolygon_four_congruent_dissection_of_similarity (n : ℕ) (hn : 3 ≤ n)
    (r : ℝ) (hr : 0 < r) (g : Plane ≃ᵢ Plane) :
    ∃ (P : Set Plane) (f : Fin 4 → (Plane ≃ᵢ Plane)),
      Dissects ((fun x => g (r • x)) '' polygon n) P f := by
  sorry
