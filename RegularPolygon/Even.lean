module

public import OddFour.Vertices

@[expose] public section

/-! An even-sided regular polygon has two perpendicular reflection axes.
Its intersection with the first quadrant is a single closed polygon. -/

noncomputable section
open Set Pentagon
open OddFour hiding Plane

namespace RegularPolygon.Quadrant

/-- Cut a finite convex hull along a coordinate axis. If orthogonal projection
preserves the hull, we need only the retained vertices and the projections. -/
private theorem clip {V : Set Plane} (hV : V.Finite) (i : Fin 2) (e : Plane) (he : e i = 1)
    (hp : ∀ x ∈ convexHull ℝ V, x - x i • e ∈ convexHull ℝ V) :
    ∃ W : Set Plane, W.Finite ∧
      convexHull ℝ W = convexHull ℝ V ∩ {x | 0 ≤ x i} := by
  let proj (x : Plane) := x - x i • e
  let W := (V ∩ {x | 0 ≤ x i}) ∪ proj '' V
  let H := convexHull ℝ W
  have cv : Convex ℝ H := convex_convexHull _ _
  refine ⟨W, (hV.inter_of_left _).union (hV.image _), ?_⟩
  apply Subset.antisymm
  · refine convexHull_min ?_ ((convex_convexHull ℝ V).inter ?_)
    · rintro _ (⟨hv,hi⟩ | ⟨x,hx,rfl⟩)
      · exact ⟨subset_convexHull ℝ V hv,hi⟩
      · exact ⟨hp x (subset_convexHull ℝ V hx), by simp [proj, he]⟩
    · intro x hx y hy a b ha hb _
      exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  -- Both the projection and a point further along the coordinate ray from x lie in H.
  have lift : convexHull ℝ V ⊆ {x | proj x ∈ H ∧ ∃ t : ℝ, 0 ≤ t ∧ x + t • e ∈ H} := by
    apply convexHull_min
    · intro x hx
      have h : proj x ∈ H := subset_convexHull ℝ W (Or.inr ⟨x,hx,rfl⟩)
      refine ⟨h, ?_⟩
      rcases le_total 0 (x i) with hi | hi
      · exact ⟨0, le_rfl, by simpa using (subset_convexHull ℝ W (Or.inl ⟨hx,hi⟩))⟩
      · exact ⟨-x i, neg_nonneg.mpr hi, by simpa [proj,sub_eq_add_neg] using h⟩
    · rintro x ⟨hx,u,hu,hxu⟩ y ⟨hy,v,hv,hyv⟩ a b ha hb hab
      constructor
      · have h := cv hx hy ha hb hab
        convert h using 1
        simp only [proj,plane_add_apply,plane_smul_apply,add_smul,mul_smul,smul_sub]
        abel
      · refine ⟨a*u+b*v, add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv), ?_⟩
        convert cv hxu hyv ha hb hab using 1
        simp only [add_smul,mul_smul,smul_add]
        abel
  rintro x ⟨hx,hi⟩
  obtain ⟨h,u,hu,hy⟩ := lift hx
  change 0 ≤ x i at hi
  by_cases hz : x i = 0
  · simpa [proj,hz] using h
  have hs : 0 < u + x i := add_pos_of_nonneg_of_pos hu (lt_of_le_of_ne hi (Ne.symm hz))
  have hc := cv h hy (div_nonneg hu hs.le) (div_nonneg hi hs.le)
    (by rw [← add_div,div_self hs.ne'])
  convert hc using 1
  apply Pentagon.Plane.ext <;> simp [proj] <;> field_simp <;> ring

variable {n : ℕ}

private theorem neg_mem (hn : Even n) {x : Plane} : -x ∈ polygon n ↔ x ∈ polygon n := by
  have h {y : Plane} (hy : y ∈ polygon n) : -y ∈ polygon n := by
    have he : linearRotate Real.pi y = -y := by apply Pentagon.Plane.ext <;> simp
    rw [← he]
    exact rotate_mem hy (by rw [Complex.exp_pi_mul_I,hn.neg_one_pow])
  exact ⟨fun hx => neg_neg x ▸ h hx,h⟩

private def piece (n : ℕ) := (polygon n ∩ {x | 0 ≤ x 0}) ∩ {x | 0 ≤ x 1}

/-- The axis projections are midpoints of a point and its mirror image. -/
private theorem piece_polygonal (h : 3 ≤ n) (hn : Even n) : Polygonal (piece n) := by
  classical
  let a : Plane := !₂[1,0]
  let b : Plane := !₂[0,1]
  have cv : Convex ℝ (polygon n) := convex_convexHull _ _
  have px (x : Plane) (hx : x ∈ polygon n) : x - x 0 • a ∈ polygon n := by
    have hr := (neg_mem hn).mpr (reflect_mem_polygon_iff.mpr hx)
    convert cv hx hr (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num) using 1
    apply Pentagon.Plane.ext <;> simp [a]; ring
  obtain ⟨V,hV,hx⟩ := clip (finite_range (vertex n)) 0 a rfl px
  change convexHull ℝ V = polygon n ∩ {x | 0 ≤ x 0} at hx
  have py (x : Plane) (hy : x ∈ convexHull ℝ V) : x - x 1 • b ∈ convexHull ℝ V := by
    rw [hx] at hy ⊢
    refine ⟨?_, by simpa [b] using hy.2⟩
    convert cv hy.1 (reflect_mem_polygon_iff.mpr hy.1) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) using 1
    apply Pentagon.Plane.ext <;> simp [b]; ring
  obtain ⟨W,hW,hw⟩ := clip hV 1 b rfl py
  rw [hx] at hw
  -- The origin, (1,0) and the projection of the next vertex span a triangle.
  let v := vertex n ⟨1,by omega⟩
  let c := v - v 0 • a
  have hs : 0 < v 1 := by
    have hn₂ : (2 : ℝ) < n := by exact_mod_cast (show 2 < n from h)
    have hn₀ : (0 : ℝ) < n := by linarith
    simp only [v,vertex,plane_vec_one,Nat.cast_one,mul_one]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity)
      ((div_lt_iff₀ hn₀).mpr (by nlinarith [Real.pi_pos]))
  have ha : a ∈ polygon n := by
    apply subset_convexHull ℝ _
    exact ⟨⟨0,by omega⟩,by apply Pentagon.Plane.ext <;> simp [vertex,a]⟩
  have hz : (0 : Plane) ∈ polygon n := by simpa [a] using px a ha
  have hc : c ∈ polygon n := px v (subset_convexHull ℝ _ (mem_range_self _))
  let L := (0 : Plane) :: a :: c :: hW.toFinset.toList
  have he : convexHull ℝ {x | x ∈ L} = piece n := by
    have hz' : (0 : Plane) ∈ piece n := by simp [piece,hz]
    have ha' : a ∈ piece n := by exact ⟨⟨ha,by simp [a]⟩,by simp [a]⟩
    have hc' : c ∈ piece n := by exact ⟨⟨hc,by simp [c,a]⟩,by simpa [c,a] using hs.le⟩
    change convexHull ℝ W = piece n at hw
    apply Subset.antisymm
    · have hcv : Convex ℝ (piece n) := hw ▸ convex_convexHull ℝ W
      apply convexHull_min _ hcv
      intro x hx
      simp only [mem_ofPred_eq,L,List.mem_cons,Finset.mem_toList,Finite.mem_toFinset] at hx
      rcases hx with rfl | rfl | rfl | hx
      · exact hz'
      · exact ha'
      · exact hc'
      · exact hw ▸ subset_convexHull ℝ W hx
    · rw [← hw]
      exact convexHull_mono (by intro x hx; simp [L,hx])
  refine ⟨[L],by simp,?_,by simpa using he.symm⟩
  simp only [List.mem_singleton,forall_eq]
  refine ⟨by simp [L], ((List.finite_toSet L).isCompact_convexHull ℝ).isClosed, ?_⟩
  exact nonempty_interior_of_triangle (p₀ := 0) (p₁ := a) (p₂ := c)
    (by simp [L]) (by simp [L]) (by simp [L]) (by simpa [planeSide,planeDet,c,a] using hs)

private def maps : Fin 4 → (Plane ≃ᵢ Plane) :=
  ![IsometryEquiv.refl Plane, reflectIsometry, IsometryEquiv.neg Plane,
    reflectIsometry.trans (IsometryEquiv.neg Plane)]

private theorem off_axes : Dense {x : Plane | x 0 ≠ 0 ∧ x 1 ≠ 0} := by
  rw [dense_iff_inter_open]
  intro U hu hU
  obtain ⟨x,hx,h⟩ := exists_mem_open_avoiding_lines
    [(0,!₂[1,0]),(0,!₂[0,1])] (by
      simp only [List.forall_mem_cons]
      refine ⟨?_,?_,by simp⟩
      · intro he; simpa using congrArg (fun y : Plane => y 0) he
      · intro he; simpa using congrArg (fun y : Plane => y 1) he) hu hU
  simp [planeSide,planeDet] at h
  exact ⟨x,hx,h.2,h.1⟩

private theorem mem_image_iff (hn : Even n) (x : Plane) (i : Fin 4) :
    x ∈ maps i '' piece n ↔ x ∈ polygon n ∧
      (if i = 0 ∨ i = 1 then 0 ≤ x 0 else x 0 ≤ 0) ∧
      (if i = 0 ∨ i = 3 then 0 ≤ x 1 else x 1 ≤ 0) := by
  have inv (y : Plane) : maps i (maps i y) = y := by
    fin_cases i <;> apply Pentagon.Plane.ext <;> simp [maps] <;> rfl
  have hm : x ∈ maps i '' piece n ↔ maps i x ∈ piece n := by
    constructor
    · rintro ⟨y,hy,rfl⟩; rwa [inv]
    · exact fun hx => ⟨_,hx,inv x⟩
  rw [hm]
  fin_cases i <;> simp [maps,piece,neg_mem hn,reflect_mem_polygon_iff,and_assoc]; rfl

/-- Reflect the first-quadrant piece across the two axes. -/
theorem dissect (h : 3 ≤ n) (hn : Even n) : Four n := by
  refine ⟨piece n,maps,dissects_of_dense (piece_polygonal h hn)
    (polygon_closed n) (polygon_closure_interior h) off_axes ?_ ?_⟩
  · intro x _
    constructor
    · intro hx
      rcases le_total 0 (x 0) with hu | hu <;> rcases le_total 0 (x 1) with hv | hv
      · exact ⟨0,(mem_image_iff hn x 0).mpr (by simp [hx,hu,hv])⟩
      · exact ⟨1,(mem_image_iff hn x 1).mpr (by simp [hx,hu,hv])⟩
      · exact ⟨3,(mem_image_iff hn x 3).mpr (by simp [hx,hu,hv])⟩
      · exact ⟨2,(mem_image_iff hn x 2).mpr (by simp [hx,hu,hv])⟩
    · rintro ⟨i,hi⟩
      exact ((mem_image_iff hn x i).mp hi).1
  · rintro x ⟨hu,hv⟩ i j
    rw [mem_image_iff hn,mem_image_iff hn]
    fin_cases i <;> fin_cases j <;> simp <;> grind

end RegularPolygon.Quadrant
