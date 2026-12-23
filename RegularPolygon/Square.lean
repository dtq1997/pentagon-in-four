module

public import OddFour.Basic
public import RegThree.Basic

@[expose] public section

/-! The square with vertices on the coordinate axes has diagonal coordinates
u = x + y and v = x - y in [-1,1]. Cut the u interval into thirds. -/

noncomputable section
open Set Pentagon
open OddFour hiding Plane
namespace RegularPolygon.Square

private def box (a b : ℝ) : Set Plane :=
  {p | a ≤ p 0 + p 1 ∧ p 0 + p 1 ≤ b ∧ -1 ≤ p 0 - p 1 ∧ p 0 - p 1 ≤ 1}

private def pt (u v : ℝ) : Plane := !₂[(u+v)/2,(u-v)/2]

private def corners (a b : ℝ) := [pt a (-1), pt a 1, pt b 1, pt b (-1)]

private theorem box_hull {a b : ℝ} (hab : a < b) :
    convexHull ℝ {p | p ∈ corners a b} = box a b := by
  apply Subset.antisymm
  · apply convexHull_min
    · intro p hp
      simp [corners] at hp
      rcases hp with rfl|rfl|rfl|rfl <;> simp [pt,box] <;> constructor <;> grind
    · rintro p ⟨h₁,h₂,h₃,h₄⟩ q ⟨k₁,k₂,k₃,k₄⟩ s t hs ht h
      simp only [box,mem_ofPred_eq,plane_add_apply,plane_smul_apply]
      refine ⟨?_,?_,?_,?_⟩
      · nlinarith [mul_le_mul_of_nonneg_left h₁ hs, mul_le_mul_of_nonneg_left k₁ ht,
          congrArg (a * ·) h]
      · nlinarith [mul_le_mul_of_nonneg_left h₂ hs, mul_le_mul_of_nonneg_left k₂ ht,
          congrArg (b * ·) h]
      · nlinarith
      · nlinarith
  rintro p ⟨h₁,h₂,h₃,h₄⟩
  let H := convexHull ℝ {x | x ∈ corners a b}
  have cv : Convex ℝ H := convex_convexHull _ _
  have edge (u : ℝ) (hu : u = a ∨ u = b) : pt u (p 0 - p 1) ∈ H := by
    have hm (v : ℝ) (hv : v = -1 ∨ v = 1) : pt u v ∈ H := by
      apply subset_convexHull
      rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp [corners]
    convert cv (hm (-1) (.inl rfl)) (hm 1 (.inr rfl))
      (show (0:ℝ) ≤ (1-(p 0-p 1))/2 by linarith)
      (show (0:ℝ) ≤ (1+(p 0-p 1))/2 by linarith) (by ring) using 1
    apply Pentagon.Plane.ext <;> simp [pt] <;> ring
  have h : 0 < b - a := by linarith
  convert cv (edge a (.inl rfl)) (edge b (.inr rfl))
    (div_nonneg (sub_nonneg.mpr h₂) h.le) (div_nonneg (sub_nonneg.mpr h₁) h.le)
    (by field_simp; ring) using 1
  apply Pentagon.Plane.ext <;> simp [pt] <;> field_simp <;> ring

private theorem square : polygon 4 = box (-1) 1 := by
  rw [← box_hull (by norm_num : (-1 : ℝ) < 1)]
  have e : vertex 4 = ![pt 1 1, pt 1 (-1), pt (-1) (-1), pt (-1) 1] := by
    funext i
    fin_cases i <;> apply Pentagon.Plane.ext <;>
      norm_num [vertex,pt, show 2*Real.pi/4 = Real.pi/2 by ring,
        show 2*Real.pi*2/4 = Real.pi by ring,
        show 2*Real.pi*3/4 = Real.pi/2 + Real.pi by ring,
        Real.sin_add_pi,Real.cos_add_pi]
  unfold polygon
  rw [e]
  congr 1
  ext x
  simp [corners]
  tauto

private def slide (i : Fin 3) : Plane ≃ᵢ Plane :=
  IsometryEquiv.constVAdd !₂[(i.val:ℝ)/3,(i.val:ℝ)/3]

private theorem strip (i : Fin 3) (x : Plane) :
    x ∈ slide i '' box (-1) (-1/3) ↔
    -1 + 2*(i.val:ℝ)/3 ≤ x 0 + x 1 ∧ x 0 + x 1 ≤ -1/3 + 2*(i.val:ℝ)/3 ∧
    -1 ≤ x 0 - x 1 ∧ x 0 - x 1 ≤ 1 := by
  have h : x ∈ slide i '' box (-1) (-1/3) ↔ (slide i).symm x ∈ box (-1) (-1/3) := by
    constructor
    · rintro ⟨p,hp,rfl⟩; simpa using hp
    · exact fun hx => ⟨_,hx,(slide i).apply_symm_apply x⟩
  let v : Plane := !₂[(i.val:ℝ)/3,(i.val:ℝ)/3]
  have he : (slide i).symm x = x - v := by
    apply (slide i).injective
    rw [IsometryEquiv.apply_symm_apply]
    change x = v + (x - v)
    abel
  rw [h,he]
  simp [box,v]
  grind

theorem dissect : RegThree.Three 4 := by
  refine ⟨box (-1) (-1/3),slide,?_,?_,?_⟩
  · refine ⟨[corners (-1) (-1/3)],by simp,?_,?_⟩
    · simp only [List.mem_singleton,forall_eq]
      refine ⟨by simp [corners], isClosed_closedPolygon _,?_⟩
      exact nonempty_interior_of_triangle (p₀ := pt (-1) (-1)) (p₁ := pt (-1) 1)
        (p₂ := pt (-1/3) 1) (by simp [corners]) (by simp [corners]) (by simp [corners])
        (by norm_num [planeSide,planeDet,pt])
    · simpa using (box_hull (by norm_num : (-1:ℝ) < -1/3)).symm
  · change (⋃ i, slide i '' box (-1) (-1/3)) = polygon 4
    rw [square]
    ext x
    simp only [mem_iUnion,strip,Fin.exists_fin_succ]
    norm_num [box]
    grind
  · intro i j hij
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra h
    obtain ⟨y,⟨hi,hj⟩,hy⟩ := exists_mem_open_avoiding_lines
      [(!₂[-1/3,0],!₂[0,-1/3]),(!₂[1/3,0],!₂[0,1/3])] (by
        simp only [List.forall_mem_cons]
        refine ⟨?_,?_,by simp⟩ <;> intro e <;>
          have := congrArg (fun p : Plane => p 0) e <;> norm_num at this)
      (isOpen_interior.inter isOpen_interior) (Set.ne_empty_iff_nonempty.mp h)
    have u := (strip i y).mp (interior_subset hi)
    have v := (strip j y).mp (interior_subset hj)
    simp [planeSide,planeDet] at hy
    fin_cases i <;> fin_cases j <;> norm_num at u v hij <;> grind

end RegularPolygon.Square
