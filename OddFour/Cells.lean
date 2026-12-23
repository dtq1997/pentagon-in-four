module

public import OddFour.Chambers
public import OddFour.Closure

@[expose] public section

/-! Retain the full-dimensional cells, closed up. Boundedness is needed
only on generic points; the same density argument handles the walls. -/
noncomputable section
open Set Filter Pentagon
open scoped Classical
namespace OddFour
variable {F : Filter ℂ} {K : Set Plane} {E : Set ℂ} {s : Finset Cut}

/-- The generic sets may come from any filter whose members are dense. -/
def DenseTests (F : Filter ℂ) := ∀ p : Plane → Prop,
  (∀ᶠ z in F, p (complexToPlane z)) → Dense {x | p x}

theorem cell_compact (hd : DenseTests F) (hk : IsCompact K) (hi : (interior (cell s)).Nonempty)
    (h : ∀ᶠ z in F, complexToPlane z ∈ cell s → complexToPlane z ∈ K) : IsCompact (cell s) := by
  have hc := ((cell_convex s).closure_interior_eq_closure_of_nonempty_interior hi).trans (cell_closed s).closure_eq
  exact hk.of_isClosed_subset (cell_closed s)
    (subset_of_generic (hd (fun x => x ∈ cell s → x ∈ K) h) hc hk.isClosed (fun _ hx => hx))

theorem cell_list (hc : IsCompact (cell s)) (hi : (interior (cell s)).Nonempty) :
    ∃ l : List Plane, 3 ≤ l.length ∧ convexHull ℝ {x | x ∈ l} = cell s := by
  obtain ⟨V,hV⟩ := cell_hull hc
  refine ⟨V.toList,?_,by simpa using hV⟩
  rw [Finset.length_toList]
  -- Two or fewer vertices lie on one proper line, as does their hull.
  apply Nat.lt_of_not_ge
  intro h
  obtain ⟨W,hw,hw'⟩ := Infinite.exists_superset_card_eq V 2 h
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hw'
  obtain ⟨x,hx,hn⟩ := (open_inter_compl_line_nonempty isOpen_interior hi hab).2
  have hm : x ∈ convexHull ℝ (V : Set Plane) := by rw [hV]; exact interior_subset hx
  have hseg := convexHull_mono (𝕜 := ℝ) (Finset.coe_subset.mpr hw) hm
  rw [Finset.coe_insert,Finset.coe_singleton,convexHull_pair] at hseg
  obtain ⟨u,v,_,_,he,rfl⟩ := hseg
  apply hn
  simpa [planeSide_self_left,planeSide_self_right] using
    planeSide_affine_comb3 a b a b a u v 0 (by rwa [add_zero])

theorem polygonal_cells {ι : Type} [Finite ι] [Nonempty ι] {t : ι → Finset Cut}
    (hc : ∀ i, IsCompact (cell (t i))) (hi : ∀ i, (interior (cell (t i))).Nonempty) :
    Polygonal (⋃ i, cell (t i)) := by
  choose l hl he using fun i => cell_list (hc i) (hi i)
  let L := (Set.finite_range l).toFinset.toList
  have hm (p : List Plane) : p ∈ L ↔ ∃ i, l i = p := by simp [L,mem_range]
  refine ⟨L,?_,?_,?_⟩
  · obtain ⟨i⟩ := ‹Nonempty ι›
    exact List.ne_nil_of_mem ((hm _).mpr ⟨i,rfl⟩)
  · intro p hp
    obtain ⟨i,rfl⟩ := (hm _).mp hp
    rw [he]; exact ⟨hl i,cell_closed _,hi i⟩
  · ext x
    simp only [mem_iUnion,hm]
    constructor
    · rintro ⟨i,hx⟩
      exact ⟨l i,⟨i,rfl⟩,by rwa [he]⟩
    rintro ⟨_,⟨i,rfl⟩,hx⟩
    exact ⟨i,by rwa [he] at hx⟩

/-- Polygonization needs no regular polygon and no group action. -/
theorem polygonize (hd : DenseTests F) (ha : AvoidsLines F) (hk : IsCompact K)
    (h : Rule (· ∈ E)) (hb : ∀ᶠ z in F, z ∈ E → complexToPlane z ∈ K)
    (hn : ¬ ∀ᶠ z in F, z ∉ E) :
    ∃ P, Polygonal P ∧ ∀ᶠ z in F, complexToPlane z ∈ P ↔ z ∈ E := by
  obtain ⟨s,hs⟩ := h.chambers ha
  let keep (t : Finset Cut) := (interior (cell t)).Nonempty ∧
    ∀ᶠ w in F, complexToPlane w ∈ cell t → w ∈ E
  let I := ↥(s.powerset.filter keep)
  let t (i : I) := i.val
  have ht (i : I) : keep (t i) := (Finset.mem_filter.mp i.property).2
  have hE : ∀ᶠ z in F, z ∈ E → ∃ i : I, complexToPlane z ∈ cell (t i) := by
    filter_upwards [hs] with z hz he
    obtain ⟨u,hu,hi,hf⟩ := hz
    have hk : keep u := ⟨⟨_,hi⟩,hf.mono fun _ hw hm => (hw hm).mpr he⟩
    exact ⟨⟨u,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hu,hk⟩⟩,interior_subset hi⟩
  have : Nonempty I := by
    by_contra he
    exact hn (hE.mono fun _ hz hm => he ⟨(hz hm).choose⟩)
  have hc (i : I) := cell_compact hd hk (ht i).1 (((ht i).2.and hb).mono fun _ h => h.2 ∘ h.1)
  refine ⟨_,polygonal_cells hc (fun i => (ht i).1),?_⟩
  filter_upwards [hE,eventually_all.mpr fun i => (ht i).2] with z hz h'
  rw [mem_iUnion]
  exact ⟨fun ⟨i,hi⟩ => h' i hi,hz⟩
end OddFour
