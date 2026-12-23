import OddFour.Basic

/-! A common change of scale preserves a dissection. Each motion of the
prototype is conjugated by the same dilation, so it is still an isometry. -/

open Set OddFour
noncomputable section

private theorem polygonal_image {P : Set Plane} (hp : Polygonal P) (s : Plane ≃ₗ[ℝ] Plane) :
    Polygonal (s '' P) := by
  let h := s.toContinuousLinearEquiv.toHomeomorph
  obtain ⟨L,hL,hl,rfl⟩ := hp
  have hull (l : List Plane) :
      convexHull ℝ {x | x ∈ l.map s} = h '' convexHull ℝ {x | x ∈ l} := by
    have e : {x | x ∈ l.map s} = s '' {x | x ∈ l} := by ext; simp
    rw [e]
    exact (s.toLinearMap.image_convexHull _).symm
  refine ⟨L.map (List.map s), by simpa using hL, ?_, ?_⟩
  · intro q hq
    obtain ⟨l,hi,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hn,hc,ho⟩ := hl l hi
    rw [hull,← h.image_interior]
    exact ⟨by simpa using hn, h.isClosedMap _ hc, ho.image _⟩
  · change h '' _ = _
    simp only [image_iUnion]
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨l,hl,hx⟩
      exact ⟨l.map s,List.mem_map_of_mem hl,by rwa [hull]⟩
    · rintro ⟨q,hq,hx⟩
      obtain ⟨l,hi,rfl⟩ := List.mem_map.mp hq
      exact ⟨l,hi,by rwa [← hull]⟩

theorem OddFour.Dissects.similarity {T P : Set Plane} {f : Fin 4 → (Plane ≃ᵢ Plane)}
    (hd : Dissects T P f) (r : ℝ) (hr : 0 < r) (g : Plane ≃ᵢ Plane) :
    ∃ (Q : Set Plane) (k : Fin 4 → (Plane ≃ᵢ Plane)),
      Dissects ((fun x => g (r • x)) '' T) Q k := by
  let s := LinearEquiv.smulOfNeZero ℝ Plane r hr.ne'
  let h := s.toContinuousLinearEquiv.toHomeomorph.trans g.toHomeomorph
  have scaled (x y : Plane) : dist (s x) (s y) = ‖r‖ * dist x y := by
    change dist (r • x) (r • y) = _
    rw [dist_eq_norm,← smul_sub,norm_smul,dist_eq_norm]
  let k (i : Fin 4) : Plane ≃ᵢ Plane :=
    ⟨s.symm.toEquiv.trans ((f i).toEquiv.trans h.toEquiv), Isometry.of_dist_eq (by
      intro x y
      obtain ⟨u,rfl⟩ := s.surjective x
      obtain ⟨v,rfl⟩ := s.surjective y
      change dist (g (s (f i (s.symm (s u))))) (g (s (f i (s.symm (s v))))) = _
      rw [s.symm_apply_apply,s.symm_apply_apply,g.dist_eq,scaled,(f i).dist_eq,scaled])⟩
  have part (i : Fin 4) : k i '' (s '' P) = h '' (f i '' P) := by
    rw [image_image,image_image]
    exact image_congr (fun x _ => congrArg (fun z => h (f i z)) (s.symm_apply_apply x))
  refine ⟨s '' P,k,polygonal_image hd.1 s,?_,?_⟩
  · change _ = h '' T
    simp_rw [part]
    rw [← image_iUnion,hd.2.1]
  · intro i j hij
    rw [part,part,← h.image_interior,← h.image_interior]
    exact disjoint_image_of_injective h.injective (hd.2.2 hij)
