module

public import OddFour.Cells
public import OddFour.Matching

@[expose] public section

/-! End of `finite.md`. All coordinates already use the unit circumradius:
the displacement, not the target polygon, was scaled in `turn n M`. -/
noncomputable section
open Set Filter Pentagon
open scoped Classical
namespace OddFour
variable {n M : ℕ} {E : Set ℂ} {P : Set Plane}

theorem clean_plane {p : Plane → Prop} (h : ∀ᶠ z in clean n M, p (complexToPlane z)) :
    ∃ (ι : Type) (_ : Finite ι) (L : ι → Plane × Plane), (∀ i, (L i).1 ≠ (L i).2) ∧
      ∀ x, Generic (motionGroup n M) L x → p x := by
  obtain ⟨ι,hi,L,hL,hp⟩ := h
  refine ⟨ι,hi,L,hL,fun x hx => ?_⟩
  obtain ⟨z,rfl⟩ := complexToPlane.surjective x
  exact hp _ hx

theorem clean_dense (n M : ℕ) : DenseTests (clean n M) := by
  intro p h
  obtain ⟨ι,hi,L,hL,hp⟩ := clean_plane h
  exact (dense_generic (motionGroup n M) hL).mono (fun x => hp x)

theorem transfer_count (h : ∀ᶠ z in clean n M, degree n M E z = hit (body n) z)
    (hp : ∀ᶠ z in clean n M, complexToPlane z ∈ P ↔ z ∈ E) :
    ∀ᶠ z in clean n M, preimageCount n M P (complexToPlane z) =
      (polygon n).indicator (fun _ => 1) (complexToPlane z) := by
  filter_upwards [h,clean_orbit hp] with z hz he
  change preimageCount _ _ _ _ = hit (body n) z
  rw [← hz,degree,preimageCount,preimageCount]
  congr 1
  apply Finset.filter_congr; intro i _
  have hi := he _ (Subgroup.inv_mem _ (motion_mem n M i))
  simpa only [preimages_eq_inv,act,LinearIsometryEquiv.apply_symm_apply,planar,mem_preimage] using hi

theorem prototype (hn : 3 ≤ n) (hr : Rule (· ∈ E))
    (h : ∀ᶠ z in clean n M, degree n M E z = hit (body n) z) :
    ∃ P, Polygonal P ∧ ∀ᶠ z in clean n M, complexToPlane z ∈ P ↔ z ∈ E := by
  apply polygonize (clean_dense n M) (fun hf hne => clean_form hf hne)
    ((Set.finite_range (vertex n)).isCompact_convexHull ℝ) hr
  · filter_upwards [h] with z hz he
    have hh := hit_pos.mpr he
    rw [degree,count_planar] at hz
    change z ∈ body n
    exact hit_pos.mp (by omega)
  intro he
  have hz := transfer_count (P := ∅) h (by simpa)
  have hd := clean_dense n M (fun x => preimageCount n M ∅ x =
    (polygon n).indicator (fun _ => 1) x) hz
  obtain ⟨x,hx,hc⟩ := hd.inter_open_nonempty _ isOpen_interior (polygon_interior_nonempty hn)
  simp [preimageCount,interior_subset hx] at hc

theorem general (hn : 5 ≤ n) (ho : Odd n) : ∃ (M : ℕ), 0 < M ∧ n ∣ M ∧
    ∃ P, Dissects (polygon n) P (motions n M) := by
  have h3 : 3 ≤ n := by omega
  obtain ⟨M,hm,hM,E,hr,h⟩ := matching hn ho
  obtain ⟨P,hp,he⟩ := prototype h3 hr h
  obtain ⟨ι,hi,L,hL,hc⟩ := clean_plane (p := fun x => preimageCount n M P x =
    (polygon n).indicator (fun _ => 1) x) (transfer_count h he)
  exact ⟨M,hm,hM,P,dissects_of_generic_count h3 hp hL hc⟩
end OddFour
