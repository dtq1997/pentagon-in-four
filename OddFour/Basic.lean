module

public import Pentagon.Plane

@[expose] public section

/-!
The objects in §§1 and 8 of the four-part dissection proof.
The plane and its two orthogonal maps are shared with the five-sided certificate.
-/
noncomputable section
open Set
namespace OddFour

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def vertex (n : ℕ) (i : Fin n) : Plane :=
  !₂[Real.cos (2 * Real.pi * (i.val : ℝ) / n),
     Real.sin (2 * Real.pi * (i.val : ℝ) / n)]

def polygon (n : ℕ) : Set Plane := convexHull ℝ (Set.range (vertex n))

/-- Each polygon is a finite real convex hull with nonempty ordinary interior. -/
def Polygonal (P : Set Plane) : Prop :=
  ∃ polys : List (List Plane), polys ≠ [] ∧
    (∀ poly ∈ polys, 3 ≤ poly.length ∧
      IsClosed (convexHull ℝ {p | p ∈ poly}) ∧
      (interior (convexHull ℝ {p | p ∈ poly})).Nonempty) ∧
    P = ⋃ poly ∈ polys, convexHull ℝ {p | p ∈ poly}

/-- The four maps act on the entire prototype. Only boundaries may be shared. -/
def Dissects (T P : Set Plane) (f : Fin 4 → (Plane ≃ᵢ Plane)) : Prop :=
  Polygonal P ∧ (⋃ i, f i '' P) = T ∧
    Pairwise fun i j => Disjoint (interior (f i '' P)) (interior (f j '' P))

def Four (n : ℕ) : Prop :=
  ∃ P : Set Plane, ∃ f : Fin 4 → (Plane ≃ᵢ Plane), Dissects (polygon n) P f

def angle (n : ℕ) : ℝ := Real.pi * ((n : ℝ) - 1) / n

def center (n M : ℕ) : Plane :=
  !₂[(1 + Real.cos (angle n)) / (4 * (M : ℝ)),
      Real.sin (angle n) / (4 * (M : ℝ))]

/-- Rotate around the midpoint of a diagonal scaled about the origin by 1/(2M). -/
def turn (n M : ℕ) : Plane ≃ᵢ Plane :=
  ((AffineIsometryEquiv.vaddConst ℝ (center n M)).symm.trans
    ((Pentagon.linearRotate (angle n)).toAffineIsometryEquiv.trans
      (AffineIsometryEquiv.vaddConst ℝ (center n M)))).toIsometryEquiv

theorem turn_apply (n M : ℕ) (p : Plane) :
    turn n M p = center n M + Pentagon.linearRotate (angle n) (p - center n M) := by
  simp [turn, vadd_eq_add, vsub_eq_sub, add_comm]

def motions (n M : ℕ) : Fin 4 → (Plane ≃ᵢ Plane) :=
  ![IsometryEquiv.refl Plane, turn n M, Pentagon.reflectIsometry,
    (turn n M).trans Pentagon.reflectIsometry]

/-- The unconditioned existence assertion for all odd side counts. -/
def OddStatement : Prop := ∀ n : ℕ, 3 ≤ n → Odd n → Four n

theorem Polygonal.closed {P : Set Plane} (hp : Polygonal P) : IsClosed P := by
  obtain ⟨polys, _, h, rfl⟩ := hp
  exact (List.finite_toSet polys).isClosed_biUnion (fun p hi => (h p hi).2.1)

theorem Polygonal.interior_nonempty {P : Set Plane} (hp : Polygonal P) :
    (interior P).Nonempty := by
  obtain ⟨polys, hn, h, rfl⟩ := hp
  obtain ⟨p, hi⟩ := List.exists_mem_of_ne_nil polys hn
  exact (h p hi).2.2.mono (interior_mono (subset_iUnion₂_of_subset p hi (Subset.refl _)))

theorem polygon_closed (n : ℕ) : IsClosed (polygon n) :=
  ((Set.finite_range (vertex n)).isCompact_convexHull ℝ).isClosed

end OddFour
