module

public import Pentagon.Core
public import Pentagon.Algebra
public import Pentagon.Geometry
public import Pentagon.Certificate
public import Pentagon.Data

@[expose] public section

/-!
# Dissection of a Regular Pentagon into Four Congruent Parts

This root module proves unconditionally in the standard 2-dimensional real Euclidean plane
`Plane = EuclideanSpace ℝ (Fin 2)` that the concrete unit regular pentagon
`regularPentagon = convexHull ℝ (Set.range pentagonVertex)` is dissected into four congruent parts
`part 0, part 1, part 2, part 3`, and deduces the general four-part congruent dissection theorem:

* **Concrete Regular Pentagon**: `pentagonVertex k = (cos(2πk/5), sin(2πk/5))` (`k : Fin 5`)
  forms five distinct extreme vertices on the unit circle with equal positive side lengths
  `2 sin(π/5) > 0`, equal diagonal lengths `2 sin(2π/5)`, and full dihedral `D₅` symmetry.
* **Finite Closed Polygons**: `prototypePart` is a nonempty finite union of non-degenerate closed
  convex polygons (`convexHull ℝ`) from `prototype.txt`, each closed, compact, and having nonempty
  topological interior.
* **Euclidean Isometries & Visualization Motions**: Each `part i` (`i : Fin 4`) is the image
  `(partIsometry i) '' prototypePart` under a concrete Euclidean metric isometry equivalence
  `Plane ≃ᵢ Plane` (`id`, `144°` rotation around `turnCenter`, reflection across the symmetry axis,
  and their composition), matching `verify.py` and the four stops (Coral, Turquoise, Gold, Violet)
  plus the return rotation (`F ∘ R⁻¹ ∘ F`, rotation by `144°` around `conj(A)`) of `demo.html`.
* **Exact Pointwise Coverage (Including Boundary)**: `(⋃ i : Fin 4, part i) = regularPentagon`.
* **Pairwise Disjoint Topological Interiors**:
  `Pairwise (fun i j : Fin 4 => Disjoint (interior (part i)) (interior (part j)))`,
  and all individual polygon cells across the four parts likewise have pairwise disjoint interiors.
-/

namespace Pentagon

/-! ### Top-Level Concrete Geometric Objects -/

/-- The finite list of closed-polygon vertex lists of the prototype piece in `Plane`. -/
noncomputable def prototypePolygons : List (List Plane) :=
  prototypePolygonsOf prototypeRaw

/-- The prototype piece in `Plane`: finite union of its closed convex polygons. -/
noncomputable def prototypePart : Set Plane :=
  prototypePartOf prototypeRaw

/-- The four congruent parts of the dissection in `Plane` (`verify.py` indexing `0, 1, 2, 3`). -/
noncomputable def part (i : Fin 4) : Set Plane :=
  partOf prototypeRaw i

/-- The four congruent parts ordered by the four stops `0, 1, 2, 3`
(Coral, Turquoise, Gold, Violet) of `demo.html`. -/
noncomputable def demoPart (t : Fin 4) : Set Plane :=
  (demoStopIsometry t) '' prototypePart

/-- Fixed world-to-canvas Euclidean isometry `(x, y) ↦ (-y, -x)` used in `demo.html`
so that the positive real symmetry axis points vertically upward on screen. -/
noncomputable def demoCameraLinear : Plane ≃ₗᵢ[ℝ] Plane where
  toFun p := !₂[-p 1, -p 0]
  map_add' p q := by
    apply Plane.ext <;> (simp; ring)
  map_smul' r p := by
    apply Plane.ext <;> simp
  invFun p := !₂[-p 1, -p 0]
  left_inv p := by apply Plane.ext <;> simp
  right_inv p := by apply Plane.ext <;> simp
  norm_map' p := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    dsimp
    rw [plane_norm_sq, plane_norm_sq]
    dsimp
    ring

noncomputable def demoCameraIsometry : Plane ≃ᵢ Plane :=
  demoCameraLinear.toAffineIsometryEquiv.toIsometryEquiv

/-! ### Regular Pentagon Dihedral Symmetry & Extreme-Vertex Characterization -/

theorem reflectIsometry_pentagonVertex (k : Fin 5) :
    reflectIsometry (pentagonVertex k) = pentagonVertex (-k) := by
  rw [← evalPoint_qPentagon k, ← evalPoint_qPentagon (-k)]
  change reflectAffine (evalPoint (qPentagon k)) = evalPoint (qPentagon (-k))
  rw [reflect_evalPoint]
  congr 1
  revert k
  decide

theorem image_reflectIsometry_regularPentagon :
    reflectIsometry '' regularPentagon = regularPentagon := by
  unfold regularPentagon
  change ⇑reflectAffine.toAffineEquiv.toAffineMap '' convexHull ℝ (Set.range pentagonVertex) = _
  rw [AffineMap.image_convexHull]
  congr 1
  ext p
  simp only [AffineEquiv.coe_toAffineMap, AffineIsometryEquiv.coe_toAffineEquiv,
    Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨-k, (reflectIsometry_pentagonVertex k).symm⟩
  · rintro ⟨k, rfl⟩
    refine ⟨pentagonVertex (-k), ⟨-k, rfl⟩, ?_⟩
    change reflectIsometry (pentagonVertex (-k)) = pentagonVertex k
    simpa using reflectIsometry_pentagonVertex (-k)

/-- Every one of the 5 vertices of `regularPentagon` is an extreme point (none lies in the
convex hull of the other 4), confirming `regularPentagon` is a genuine non-degenerate pentagon. -/
theorem pentagonVertex_extreme (k : Fin 5) :
    pentagonVertex k ∉ convexHull ℝ (Set.range pentagonVertex \ {pentagonVertex k}) := by
  have hdec : ∀ i : Fin 5,
      (qSide (qPentagon (i + 1)) (qPentagon (i + 4)) (qPentagon i)).isPos = true ∧
      ∀ j : Fin 5, j ≠ i →
        (qSide (qPentagon (i + 4)) (qPentagon (i + 1)) (qPentagon j)).isNonneg = true := by
    decide
  obtain ⟨hpos_k, hnn_others⟩ := hdec k
  have hstrict : 0 < planeSide (pentagonVertex (k + 1)) (pentagonVertex (k + 4)) (pentagonVertex k) := by
    rw [← evalPoint_qPentagon (k + 1), ← evalPoint_qPentagon (k + 4), ← evalPoint_qPentagon k]
    exact planeSide_evalPoint_pos hpos_k
  intro hmem
  have hle : 0 ≤ planeSide (pentagonVertex (k + 4)) (pentagonVertex (k + 1)) (pentagonVertex k) := by
    refine planeSide_nonneg_on_convexHull
      (pentagonVertex (k + 4)) (pentagonVertex (k + 1)) ?_ (pentagonVertex k) hmem
    rintro p ⟨⟨j, rfl⟩, hne_singleton⟩
    have hjk : j ≠ k := fun h => hne_singleton (congr_arg pentagonVertex h)
    rw [← evalPoint_qPentagon (k + 4), ← evalPoint_qPentagon (k + 1), ← evalPoint_qPentagon j]
    exact planeSide_evalPoint_nonneg (hnn_others j hjk)
  rw [planeSide_anticomm] at hle
  linarith

/-! ### Unconditional Geometric Consequences of the Verified Certificate -/

theorem prototypePolygons_length_pos : 0 < prototypePolygons.length := by
  have hs := checkFullDissection_sound dissection_certificate_valid
  simpa [prototypePolygons, prototypePolygonsOf] using hs.1

theorem prototypePolygons_ne_nil : prototypePolygons ≠ [] :=
  List.ne_nil_of_length_pos prototypePolygons_length_pos

theorem prototypePolygons_valid :
    ∀ poly ∈ prototypePolygons,
      3 ≤ poly.length ∧
      IsClosed (closedPolygon poly) ∧
      IsCompact (closedPolygon poly) ∧
      (interior (closedPolygon poly)).Nonempty := by
  intro poly hpoly
  have hs := checkFullDissection_sound dissection_certificate_valid
  obtain ⟨h3, hcl, hint⟩ := hs.2.1 poly hpoly
  exact ⟨h3, hcl, isCompact_closedPolygon poly, hint⟩

theorem isCompact_prototypePart : IsCompact prototypePart := by
  unfold prototypePart prototypePartOf
  have hfin : ({poly | poly ∈ prototypePolygonsOf prototypeRaw} : Set (List Plane)).Finite := by
    simp
  exact hfin.isCompact_biUnion (fun poly _ => isCompact_closedPolygon poly)

theorem isClosed_prototypePart : IsClosed prototypePart :=
  isCompact_prototypePart.isClosed

theorem nonempty_interior_prototypePart : (interior prototypePart).Nonempty := by
  cases h : prototypePolygons with
  | nil => exact absurd h prototypePolygons_ne_nil
  | cons p0 rest =>
    have hp0_mem : p0 ∈ prototypePolygons := by simp [h]
    obtain ⟨_, _, _, ⟨x, hx⟩⟩ := prototypePolygons_valid p0 hp0_mem
    refine ⟨x, interior_mono ?_ hx⟩
    intro z hz
    unfold prototypePart prototypePartOf
    exact Set.mem_iUnion₂.mpr ⟨p0, hp0_mem, hz⟩

/-- Each of the 4 parts is the image of the single `prototypePart` under the corresponding
Euclidean metric isometry `partIsometry i : Plane ≃ᵢ Plane`. -/
theorem part_eq_isometry_image (i : Fin 4) :
    part i = (partIsometry i) '' prototypePart :=
  partOf_eq_image_prototypePartOf prototypeRaw i

theorem part_isometry (i : Fin 4) : Isometry (partIsometry i) :=
  (partIsometry i).isometry

theorem isCompact_part (i : Fin 4) : IsCompact (part i) := by
  rw [part_eq_isometry_image i]
  exact isCompact_prototypePart.image (partIsometry i).continuous

theorem isClosed_part (i : Fin 4) : IsClosed (part i) :=
  (isCompact_part i).isClosed

theorem nonempty_interior_part (i : Fin 4) : (interior (part i)).Nonempty := by
  rw [part_eq_isometry_image i]
  change (interior (⇑(partIsometry i).toHomeomorph '' prototypePart)).Nonempty
  rw [← (partIsometry i).toHomeomorph.image_interior]
  exact nonempty_interior_prototypePart.image _

/-- Exact pointwise set equality (including all interior and boundary points):
the union of the four congruent parts equals the concrete regular pentagon in `Plane`. -/
theorem parts_iUnion_eq_regularPentagon :
    (⋃ i : Fin 4, part i) = regularPentagon :=
  (checkFullDissection_sound dissection_certificate_valid).2.2.1

/-- Pointwise boundary-inclusive coverage equivalence for every point `p` in `Plane`. -/
theorem mem_regularPentagon_iff_exists_part (p : Plane) :
    p ∈ regularPentagon ↔ ∃ i : Fin 4, p ∈ part i := by
  rw [← parts_iUnion_eq_regularPentagon, Set.mem_iUnion]

/-- The topological interiors of the four congruent parts are pairwise disjoint in `Plane`. -/
theorem parts_pairwise_disjoint_interior :
    Pairwise (fun i j : Fin 4 => Disjoint (interior (part i)) (interior (part j))) :=
  (checkFullDissection_sound dissection_certificate_valid).2.2.2.1

/-- All individual closed convex polygons across the 4 parts have pairwise disjoint
topological interiors in `Plane`. -/
theorem all_cells_pairwise_disjoint_interior
    (i₁ i₂ : Fin 4) (r₁ r₂ : Nat) (poly₁ poly₂ : List Plane)
    (h₁ : nthOpt prototypePolygons r₁ = some poly₁)
    (h₂ : nthOpt prototypePolygons r₂ = some poly₂)
    (hne : (i₁, r₁) ≠ (i₂, r₂)) :
    Disjoint (interior (closedPolygon (poly₁.map (partIsometry i₁))))
             (interior (closedPolygon (poly₂.map (partIsometry i₂)))) := by
  have hr1_lt : r₁ < prototypeRaw.length := by
    have := nthOpt_lt_length prototypePolygons r₁ h₁
    simpa [prototypePolygons, prototypePolygonsOf] using this
  have hr2_lt : r₂ < prototypeRaw.length := by
    have := nthOpt_lt_length prototypePolygons r₂ h₂
    simpa [prototypePolygons, prototypePolygonsOf] using this
  have hs := checkFullDissection_sound dissection_certificate_valid
  unfold prototypePolygons prototypePolygonsOf at h₁ h₂
  rw [nthOpt_map] at h₁ h₂
  cases ha1 : nthOpt prototypeRaw r₁ with
  | none => simp [ha1] at h₁
  | some atom₁ =>
    cases ha2 : nthOpt prototypeRaw r₂ with
    | none => simp [ha2] at h₂
    | some atom₂ =>
      simp only [ha1, ha2, Option.map_some, Option.some.injEq] at h₁ h₂
      subst h₁; subst h₂
      rw [← closedPolygon_transformAtom i₁ atom₁, ← closedPolygon_transformAtom i₂ atom₂]
      refine hs.2.2.2.2
        (i₁.val * prototypeRaw.length + r₁)
        (i₂.val * prototypeRaw.length + r₂)
        (transformAtom i₁ atom₁)
        (transformAtom i₂ atom₂)
        (nthOpt_allCells_index i₁ ha1)
        (nthOpt_allCells_index i₂ ha2)
        ?_
      intro hidx
      apply hne
      have hi : i₁ = i₂ := by
        fin_cases i₁ <;> fin_cases i₂ <;> simp at hidx ⊢ <;> omega
      subst hi
      have hr : r₁ = r₂ := by omega
      exact Prod.ext rfl hr

/-! ### Correspondence with the Interactive Visualization `demo.html` -/

theorem demoPart_eq_part (t : Fin 4) :
    demoPart t = part (demoToPartIndex t) := by
  unfold demoPart
  rw [demoStopIsometry_eq_partIsometry, part_eq_isometry_image]

/-- The full cycle of rigid motions connecting the 4 stops Coral (`0`) → Turquoise (`1`) →
Gold (`2`) → Violet (`3`) → Coral (`0`) in `demo.html`:
* `0 → 1`: reflection `F = reflectIsometry` across the symmetry axis,
* `1 → 2`: `+4π/5` (`+144°`) rotation `R = turnIsometry` around `A = turnCenter`,
* `2 → 3`: reflection `F = reflectIsometry` across the symmetry axis,
* `3 → 0`: `+4π/5` (`+144°`) rotation `returnTurnIsometry = F ∘ R⁻¹ ∘ F` around `conj(A) = returnTurnCenter`. -/
theorem demo_successive_motions :
    demoPart 1 = reflectIsometry '' (demoPart 0) ∧
    demoPart 2 = turnIsometry '' (demoPart 1) ∧
    demoPart 3 = reflectIsometry '' (demoPart 2) ∧
    demoPart 0 = returnTurnIsometry '' (demoPart 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold demoPart
    rw [← Set.image_comp]
    have hcomp : (reflectIsometry ∘ demoStopIsometry 0) = ⇑(demoStopIsometry 1) := by
      funext p
      exact reflectIsometry_involutive p
    rw [hcomp]
  · unfold demoPart
    have h1 : ⇑(demoStopIsometry 1) = id := rfl
    rw [h1, Set.image_id]
    rfl
  · unfold demoPart
    rw [← Set.image_comp]
    rfl
  · unfold demoPart
    rw [← Set.image_comp, returnTurnIsometry_eq_conj]
    have hcomp :
        (⇑(reflectIsometry.trans (turnIsometry.symm.trans reflectIsometry)) ∘
          ⇑(demoStopIsometry 3)) = ⇑(demoStopIsometry 0) := by
      funext p
      change reflectIsometry (turnIsometry.symm (reflectIsometry (reflectIsometry (turnIsometry p)))) =
        reflectIsometry p
      rw [reflectIsometry_involutive, IsometryEquiv.symm_apply_apply]
    rw [hcomp]

/-- Explicit conjugate formula `F ∘ R⁻¹ ∘ F` for the Violet-to-Coral return motion. -/
theorem demo_return_motion_conj :
    returnTurnIsometry = reflectIsometry.trans (turnIsometry.symm.trans reflectIsometry) ∧
    demoPart 0 = (reflectIsometry.trans (turnIsometry.symm.trans reflectIsometry)) '' (demoPart 3) := by
  exact ⟨returnTurnIsometry_eq_conj, returnTurnIsometry_eq_conj ▸ demo_successive_motions.2.2.2⟩

theorem demoParts_iUnion_eq_regularPentagon :
    (⋃ t : Fin 4, demoPart t) = regularPentagon := by
  have hperm : (⋃ t : Fin 4, demoPart t) = ⋃ i : Fin 4, part i := by
    ext p
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨t, ht⟩
      rw [demoPart_eq_part t] at ht
      exact ⟨demoToPartIndex t, ht⟩
    · rintro ⟨i, hi⟩
      refine ⟨demoToPartIndex.symm i, ?_⟩
      rw [demoPart_eq_part, Equiv.apply_symm_apply]
      exact hi
  rw [hperm, parts_iUnion_eq_regularPentagon]

theorem demoParts_pairwise_disjoint_interior :
    Pairwise (fun t₁ t₂ : Fin 4 => Disjoint (interior (demoPart t₁)) (interior (demoPart t₂))) := by
  intro t₁ t₂ hne
  rw [demoPart_eq_part, demoPart_eq_part]
  exact parts_pairwise_disjoint_interior (demoToPartIndex.injective.ne hne)

/-! ### Complete Unconditional Concrete and General Existence Theorems -/

/-- **Concrete Dissection Theorem**.
In the standard 2D real Euclidean plane `Plane = EuclideanSpace ℝ (Fin 2)`:
1. `regularPentagon = convexHull ℝ (Set.range pentagonVertex)` is a non-degenerate closed regular
   pentagon whose 5 distinct extreme vertices lie on the unit circle with equal positive side
   lengths `2 sin(π/5) > 0`, equal diagonal lengths `2 sin(2π/5)`, and `2π/5` rotational symmetry.
2. `prototypePart` is a nonempty finite union of closed convex polygons (`prototypePolygons`), each
   having at least 3 vertices, closed, compact, and nonempty topological interior.
3. For each `i : Fin 4`, `partIsometry i : Plane ≃ᵢ Plane` is a bijective Euclidean isometry and
   `part i = ⋃ poly ∈ prototypePolygons, closedPolygon (poly.map (partIsometry i))` equals the
   isometric image `(partIsometry i) '' prototypePart`.
4. The union `⋃ i : Fin 4, part i` equals `regularPentagon` pointwise (including all boundary points).
5. The topological interiors `interior (part i)` (`i : Fin 4`) are nonempty and pairwise disjoint. -/
theorem regularPentagon_four_congruent_dissection :
    (regularPentagon = convexHull ℝ (Set.range pentagonVertex) ∧
     Function.Injective pentagonVertex ∧
     (∀ k : Fin 5, pentagonVertex k ∉ convexHull ℝ (Set.range pentagonVertex \ {pentagonVertex k})) ∧
     (∀ k : Fin 5, dist (pentagonVertex k) 0 = 1) ∧
     0 < pentagonSideLength ∧
     (∀ k : Fin 5, dist (pentagonVertex (k + 1)) (pentagonVertex k) = pentagonSideLength) ∧
     (∀ k : Fin 5, dist (pentagonVertex (k + 2)) (pentagonVertex k) = pentagonDiagonalLength) ∧
     (∀ k : Fin 5, pentagonRotation (pentagonVertex k) = pentagonVertex (k + 1))) ∧
    (0 < prototypePolygons.length ∧
     prototypePart = (⋃ poly ∈ prototypePolygons, closedPolygon poly) ∧
     (∀ poly ∈ prototypePolygons,
       3 ≤ poly.length ∧ IsClosed (closedPolygon poly) ∧ (interior (closedPolygon poly)).Nonempty)) ∧
    (∀ i : Fin 4,
      Isometry (partIsometry i) ∧
      Function.Bijective (partIsometry i) ∧
      part i = (⋃ poly ∈ prototypePolygons, closedPolygon (poly.map (partIsometry i))) ∧
      part i = (partIsometry i) '' prototypePart ∧
      IsClosed (part i) ∧
      (interior (part i)).Nonempty) ∧
    (⋃ i : Fin 4, part i) = regularPentagon ∧
    Pairwise (fun i j : Fin 4 => Disjoint (interior (part i)) (interior (part j))) := by
  refine ⟨?_, ?_, ?_, parts_iUnion_eq_regularPentagon, parts_pairwise_disjoint_interior⟩
  · exact ⟨rfl,
           pentagonVertex_injective,
           pentagonVertex_extreme,
           dist_pentagonVertex_zero,
           pentagonSideLength_pos,
           dist_pentagonVertex_succ,
           dist_pentagonVertex_add_two,
           pentagonRotation_pentagonVertex⟩
  · refine ⟨prototypePolygons_length_pos, rfl, fun poly hpoly => ?_⟩
    obtain ⟨h3, hcl, _, hint⟩ := prototypePolygons_valid poly hpoly
    exact ⟨h3, hcl, hint⟩
  · intro i
    exact ⟨(partIsometry i).isometry,
           (partIsometry i).bijective,
           rfl,
           part_eq_isometry_image i,
           isClosed_part i,
           nonempty_interior_part i⟩

/-- **General Four-Part Congruent Dissection Theorem (Pure Mathlib Formulation)**.
Deduced directly from the concrete construction: in `EuclideanSpace ℝ (Fin 2)`, there exist a
nonempty finite family `polys` of closed convex polygons (`convexHull ℝ`) with nonempty interiors,
their union `proto`, and four Euclidean metric isometries `isos : Fin 4 → (Plane ≃ᵢ Plane)` such
that the four isometric copies `(isos i) '' proto` cover `convexHull ℝ (Set.range pentagonVertex)`
pointwise (including boundaries) and have pairwise disjoint topological interiors. -/
theorem exists_regularPentagon_four_congruent_dissection :
    ∃ (polys : List (List (EuclideanSpace ℝ (Fin 2))))
      (proto : Set (EuclideanSpace ℝ (Fin 2)))
      (isos : Fin 4 → (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))),
      polys ≠ [] ∧
      (∀ poly ∈ polys,
        3 ≤ poly.length ∧
        IsClosed (convexHull ℝ {p | p ∈ poly}) ∧
        (interior (convexHull ℝ {p | p ∈ poly})).Nonempty) ∧
      proto = (⋃ poly ∈ polys, convexHull ℝ {p | p ∈ poly}) ∧
      IsClosed proto ∧
      (interior proto).Nonempty ∧
      (⋃ i : Fin 4, (isos i) '' proto) = convexHull ℝ (Set.range pentagonVertex) ∧
      Pairwise (fun i j : Fin 4 =>
        Disjoint (interior ((isos i) '' proto)) (interior ((isos j) '' proto))) := by
  refine ⟨prototypePolygons, prototypePart, partIsometry,
    prototypePolygons_ne_nil, ?_, rfl, isClosed_prototypePart, nonempty_interior_prototypePart,
    ?_, ?_⟩
  · intro poly hpoly
    obtain ⟨h3, hcl, _, hint⟩ := prototypePolygons_valid poly hpoly
    exact ⟨h3, hcl, hint⟩
  · change (⋃ i : Fin 4, (partIsometry i) '' prototypePart) = regularPentagon
    simpa only [← part_eq_isometry_image] using parts_iUnion_eq_regularPentagon
  · intro i j hij
    simpa only [← part_eq_isometry_image] using parts_pairwise_disjoint_interior hij

end Pentagon
