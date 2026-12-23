module

public import OddFour
public import RegularPolygon.Even
public import RegularPolygon.Similarity

@[expose] public section

/-!
# Every regular polygon can be divided into four congruent parts

The vertices of `polygon n` are the `n`th roots of unity in the Euclidean plane.
The polygon includes its boundary. The prototype `P` is a finite union of closed
convex polygons with nonempty interior. A single isometry moves the whole of
`P` to each of the four parts, even when `P` is disconnected.
-/

open OddFour

/-- Four congruent copies cover the regular n-gon and have disjoint interiors. -/
theorem regularPolygon_four_congruent_dissection (n : ℕ) (hn : 3 ≤ n) :
    ∃ (P : Set Plane) (f : Fin 4 → (Plane ≃ᵢ Plane)),
      Polygonal P ∧ (⋃ i, f i '' P) = polygon n ∧
      Pairwise fun i j => Disjoint (interior (f i '' P)) (interior (f j '' P)) := by
  rcases Nat.even_or_odd n with he | ho
  · exact RegularPolygon.Quadrant.dissect hn he
  · exact OddFour.odd n hn ho

/-- The same conclusion for every positive circumradius and every placement
of the polygon in the plane. -/
theorem regularPolygon_four_congruent_dissection_of_similarity (n : ℕ) (hn : 3 ≤ n)
    (r : ℝ) (hr : 0 < r) (g : Plane ≃ᵢ Plane) :
    ∃ (P : Set Plane) (f : Fin 4 → (Plane ≃ᵢ Plane)),
      Dissects ((fun x => g (r • x)) '' polygon n) P f := by
  obtain ⟨P,f,h⟩ := regularPolygon_four_congruent_dissection n hn
  exact Dissects.similarity (P := P) (f := f) (T := polygon n) h r hr g
