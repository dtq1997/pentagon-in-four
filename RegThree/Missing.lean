module

public import RegThree.Owners

@[expose] public section

noncomputable section
/-! If one copy held all the corners, its convex hull could not move strictly
inside itself. Compactness suffices; no area or classification of symmetries. -/
namespace RegThree
open Set Complex Function

private theorem onto_compact {V : Set ℂ} (h : IsCompact V) (g : Iso) (hg : MapsTo g V V) :
    g '' V = V := by
  refine Subset.antisymm (image_subset_iff.mpr hg) fun z hz => ?_
  obtain ⟨_,_,φ,hφ,ht⟩ := h.tendsto_subseq (x := fun k => g^[k] z) fun k => (hg.iterate k) hz
  rw [← (h.image g.continuous).isClosed.closure_eq,Metric.mem_closure_iff]
  intro ε he
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq ε he
  have hl := hN N le_rfl (N+1) (Nat.le_succ _)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_lt (hφ (Nat.lt_succ_self N))
  have dist_inv (x : ℂ) (m : ℕ) : dist (g^[m] z) (g^[m] x) = dist z x := by
    induction m with
    | zero => rfl
    | succ m ih => rw [iterate_succ_apply',iterate_succ_apply',g.dist_eq,ih]
  refine ⟨_,⟨_,(hg.iterate k) hz,rfl⟩,?_⟩
  simp only [comp_apply,hk,add_assoc,iterate_add_apply g (φ N),dist_inv,iterate_succ_apply'] at hl
  exact hl

namespace Layout
variable {n : ℕ} {L : Layout n} {i : Fin 3} {p : ℂ}

theorem missing (hn : 5 ≤ n) (hs : L.Separate) (i : Fin 3) : ¬ crown n 1 ⊆ L.part i := by
  intro hall
  obtain ⟨j,hji⟩ := exists_ne i
  let g := L.rel i j
  have hm : g '' crown n 1 ⊆ L.part j := (image_mono hall).trans (L.rel_part i j).subset
  have ht : convexHull ℝ (g '' crown n 1) ⊆ frame n 1 :=
    convexHull_min (hm.trans (L.sub j)) (convex_convexHull ..)
  have hf := crown_finite (by omega : 0 < n)
  have he : convexHull ℝ (g '' crown n 1) = frame n 1 := by
    rw [← iso_hull] at ht ⊢
    exact onto_compact (hf.isCompact_convexHull ℝ) g (image_subset_iff.mp ht)
  have h1 : (1:ℂ) ∈ crown n 1 := rfl
  obtain ⟨w,hw⟩ := finite_winner (hf.image g) ⟨_,mem_image_of_mem g h1⟩ (dir n 1) true
  have hv := hw.hull
  rw [he] at hv
  have ew : w = 1 := hv.unique (side_wins hn one_ne_zero h1 true) (dir_ne hn one_ne_zero)
  exact hji (owner hn hs h1 (ew ▸ hm hw.mem) (hall h1))

theorem short_start (hn : 5 ≤ n) (hs : L.Separate) :
    ∃ i p, L.Contact i p ∧ p + dir n (L.radius i p) ∉ L.P := by
  have hpos : 0 < n := by omega
  let : NeZero n := ⟨hpos.ne'⟩
  obtain ⟨i,hi⟩ := L.covered (subset_convexHull ℝ _ (show (1:ℂ) ∈ crown n 1 from rfl))
  obtain ⟨q,hq,he⟩ := hi
  have hc : L.Contact i q := ⟨hq,by rw [he]; rfl⟩
  by_contra! h
  apply missing hn hs i
  intro z hz
  let r := L.radius i ((L.f i).symm z)
  have hr : r ∈ crown n (L.base i) := L.radius_mem i (by rwa [IsometryEquiv.apply_symm_apply])
  obtain ⟨k,_,hk⟩ := (root_primitive hpos).eq_pow_of_pow_eq_one (show (r/L.radius i q)^n = 1 from
    Eq.trans (crown_div (L.base_ne i) hr hc.rad) (one_pow _))
  have ht (m : ℕ) : ∃ w, L.Contact i w ∧ L.radius i w = root n ^ m * L.radius i q := by
    induction m with
    | zero => exact ⟨_,hc,by rw [pow_zero,one_mul]⟩
    | succ m ih =>
      obtain ⟨w,hw,hw'⟩ := ih
      let u := w + dir n (L.radius i w)
      have hu : L.radius i u = L.radius i w * root n := by
        rw [← add_dir]; exact add_sub_right_comm ..
      have hm : L.radius i u ∈ crown n (L.base i) := hu.symm ▸ next_mem hw.rad hpos
      refine ⟨u,⟨h i w hw,?_⟩,by rw [hu,hw',pow_succ]; ring⟩
      have ha := L.radius_pull i (L.f i u)
      rw [IsometryEquiv.symm_apply_apply] at ha
      change (L.radius i u)^n = (L.base i)^n at hm
      rw [ha,mul_pow,mul_eq_left₀ (pow_ne_zero _ (L.base_ne i))] at hm
      change (L.f i u)^n = 1^n
      split at hm
      · simpa using congrArg (fun x => star x) hm
      · simpa using hm
  obtain ⟨w,hw,hw'⟩ := ht k
  have heq : L.radius i w = r := by rw [hw',hk,div_mul_cancel₀ _ (crown_ne hc.rad hpos (L.base_ne i))]
  exact ⟨_,hw.mem,by rw [show w = (L.f i).symm z from sub_left_inj.mp heq,IsometryEquiv.apply_symm_apply]⟩
end Layout
end RegThree
