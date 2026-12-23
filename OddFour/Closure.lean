module

public import OddFour.Basic

@[expose] public section

/-! §8. Dense-set agreement suffices for closed polygonal pieces, including boundaries. -/
noncomputable section
open Set
namespace OddFour

theorem Polygonal.closure_interior {P : Set Plane} (hp : Polygonal P) :
    closure (interior P) = P := by
  refine Subset.antisymm (closure_minimal interior_subset hp.closed) ?_
  obtain ⟨polys, _, h, rfl⟩ := hp
  intro x hx
  obtain ⟨p, hxp⟩ := mem_iUnion.mp hx
  obtain ⟨hi, hxc⟩ := mem_iUnion.mp hxp
  have hc := (convex_convexHull ℝ {v : Plane | v ∈ p}).closure_interior_eq_closure_of_nonempty_interior
    (h p hi).2.2
  exact closure_mono (interior_mono (subset_iUnion₂_of_subset p hi (Subset.refl _)))
    (hc.symm ▸ (subset_closure hxc : x ∈ closure (convexHull ℝ {v : Plane | v ∈ p})))

theorem Polygonal.image_closure_interior {P : Set Plane} (hp : Polygonal P)
    (f : Plane ≃ᵢ Plane) : closure (interior (f '' P)) = f '' P := by
  change closure (interior (f.toHomeomorph '' P)) = f.toHomeomorph '' P
  rw [← Homeomorph.image_interior, ← Homeomorph.image_closure, hp.closure_interior]

/-- Agreement away from exceptional lines gives inclusion of the full closed sets. -/
theorem subset_of_generic {T U E : Set Plane} (hE : Dense E)
    (hT : closure (interior T) = T) (hU : IsClosed U)
    (h : ∀ x ∈ E, x ∈ T → x ∈ U) : T ⊆ U := by
  have hi : interior T ∩ E ⊆ U := fun x hx => h x hx.2 (interior_subset hx.1)
  have ht : interior T ⊆ U :=
    (hE.open_subset_closure_inter isOpen_interior).trans (closure_minimal hi hU)
  exact hT ▸ (closure_minimal ht hU : closure (interior T) ⊆ U)

/-- A perfect matching on a dense set must cover the whole frame, with no overlap
of topological interiors. Membership on the dense set is checked in both directions. -/
theorem dissects_of_dense {T P E : Set Plane} {f : Fin 4 → (Plane ≃ᵢ Plane)}
    (hp : Polygonal P) (ht : IsClosed T) (ht' : closure (interior T) = T)
    (he : Dense E)
    (hmem : ∀ x ∈ E, x ∈ T ↔ ∃ i, x ∈ f i '' P)
    (huniq : ∀ x ∈ E, ∀ i j, x ∈ f i '' P → x ∈ f j '' P → i = j) :
    Dissects T P f := by
  refine ⟨hp, Subset.antisymm ?_ ?_, ?_⟩
  · refine iUnion_subset fun i => subset_of_generic he (hp.image_closure_interior (f i)) ht ?_
    exact fun x hx hi => (hmem x hx).mpr ⟨i, hi⟩
  · have hc : IsClosed (⋃ i, f i '' P) := by
      refine isClosed_iUnion_of_finite fun i => ?_
      exact (f i).toHomeomorph.isClosedMap _ hp.closed
    exact subset_of_generic he ht' hc fun x hx h => mem_iUnion.mpr ((hmem x hx).mp h)
  · intro i j hij
    refine Set.disjoint_iff_inter_eq_empty.mpr ?_
    by_contra h
    obtain ⟨x, ⟨hi, hj⟩, hx⟩ := he.inter_open_nonempty _
      (isOpen_interior.inter isOpen_interior) (Set.ne_empty_iff_nonempty.mp h)
    exact hij (huniq x hx i j (interior_subset hi) (interior_subset hj))

end OddFour
