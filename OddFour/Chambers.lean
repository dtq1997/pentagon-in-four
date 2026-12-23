module

public import OddFour.Polytope

@[expose] public section

/-! A finite Boolean rule is locally constant off its walls. Each regular
point lies inside one of finitely many closed cells on which the same
answer is given at every regular point. -/
noncomputable section
open Set Filter Topology Pentagon
open scoped Classical
namespace OddFour
variable {F : Filter ℂ} {p : ℂ → Prop}

/-- Only the zero sets of nonzero affine forms need to be excluded. -/
def AvoidsLines (F : Filter ℂ) := ∀ {f : ℂ → ℝ}, Form f → (∃ z, f z ≠ 0) → ∀ᶠ z in F, f z ≠ 0

theorem one_cut (ha : AvoidsLines F) (f : Cut) {z : ℂ} (h : 0 < f.val z) :
    complexToPlane z ∈ interior (cell {f}) ∧
    ∀ᶠ w in F, complexToPlane w ∈ cell {f} → 0 < f.val w := by
  have he : cell {f} = {x | 0 ≤ evalCut f x} := by ext; simp [cell]
  rw [he]
  constructor
  · apply mem_interior_iff_mem_nhds.mpr
    exact (cut_cont f).continuousAt (le_mem_nhds (by simpa [evalCut] using h))
  filter_upwards [ha f.property ⟨z,h.ne'⟩] with w hw hm
  exact lt_of_le_of_ne (by simpa [evalCut] using hm) hw.symm

theorem Rule.chambers (h : Rule p) (ha : AvoidsLines F) : ∃ s : Finset Cut, ∀ᶠ z in F,
    ∃ t ⊆ s, complexToPlane z ∈ interior (cell t) ∧
      ∀ᶠ w in F, complexToPlane w ∈ cell t → (p w ↔ p z) := by
  induction h with
  | @lt f hf =>
    by_cases h : ∃ z, f z ≠ 0
    · let a : Cut := ⟨f,hf⟩
      let b : Cut := ⟨fun z => 0 - f z,(Form.const 0).sub hf⟩
      refine ⟨{a,b},?_⟩
      filter_upwards [ha hf h] with z hz
      rcases hz.lt_or_gt with hn|hp
      · obtain ⟨hi,hb⟩ := one_cut ha (z:=z) b (sub_pos.mpr hn)
        refine ⟨{b},by simp,hi,?_⟩
        filter_upwards [hb] with w hw hm
        exact iff_of_false (sub_pos.mp (hw hm)).not_gt hn.not_gt
      obtain ⟨hi,ha⟩ := one_cut ha (z:=z) a hp
      refine ⟨{a},by simp,hi,?_⟩
      filter_upwards [ha] with w hw hm
      exact iff_of_true (hw hm) hp
    push Not at h
    exact ⟨∅,Eventually.of_forall fun z => ⟨∅,Finset.Subset.refl _,by simp [cell],by simp [h]⟩⟩
  | neg _ ih =>
    obtain ⟨s,hs⟩ := ih
    refine ⟨s,?_⟩
    filter_upwards [hs] with z hz
    obtain ⟨t,ht,hi,he⟩ := hz
    exact ⟨t,ht,hi,he.mono fun _ h hm => not_congr (h hm)⟩
  | both _ _ ih ik =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨u,hu⟩ := ik
    refine ⟨s ∪ u,?_⟩
    filter_upwards [hs,hu] with z hz hw
    obtain ⟨t,ht,hi,he⟩ := hz
    obtain ⟨v,hv,hj,hf⟩ := hw
    have e : cell (t ∪ v) = cell t ∩ cell v := by ext; simp [cell,or_imp,forall_and]
    refine ⟨t ∪ v,Finset.union_subset_union ht hv,by rw [e,interior_inter]; exact ⟨hi,hj⟩,?_⟩
    filter_upwards [he,hf] with w h₁ h₂ hm
    rw [e] at hm
    exact and_congr (h₁ hm.1) (h₂ hm.2)
end OddFour
