module

public import RegThree.Jump

@[expose] public section

noncomputable section
/-! A nonzero ray jump exhibits a nontrivial supporting face of one cell. -/
namespace RegThree
open Set Complex

def height (d : ℂ) : ℂ →ₗ[ℝ] ℝ where
  toFun z := (z/d).im
  map_add' x y := by simp [add_div]
  map_smul' c x := by simp [real_smul,mul_div_assoc]

@[simp] theorem height_neg (d z : ℂ) : height (-d) z = -height d z := by
  change (z/(-d)).im = -(z/d).im; rw [div_neg,neg_im]

@[simp] theorem height_self (d : ℂ) : height d d = 0 := by
  change (d/d).im = 0; by_cases h : d = 0 <;> simp [h]

theorem height_line (z d : ℂ) (a : ℝ) : height d (z + a • d) = height d z := by rw [map_add,map_smul,height_self,smul_zero,add_zero]

variable {C P V : Set ℂ} {x y d z : ℂ}

theorem height_eq (hd : d ≠ 0) : height d y = height d x ↔ ∃ a : ℝ, y = x + a • d := by
  constructor
  · intro h
    have hi : ((y-x)/d).im = 0 := show height d (y-x) = 0 by rw [map_sub,h,sub_self]
    refine ⟨((y-x)/d).re,?_⟩
    rw [real_smul,conj_eq_iff_re.mp (conj_eq_iff_im.mpr hi),div_mul_cancel₀ _ hd,add_sub_cancel]
  · rintro ⟨a,rfl⟩; exact height_line ..

theorem left_side (hd : d ≠ 0) : Side C z d (d*I) ↔ ∃ w ∈ C, height d z < height d w := by
  unfold Side
  rw [mul_comm d I,mul_div_cancel_right₀ _ hd,I_im]
  simp only [mul_one,show ∀ w : ℂ, ((w-z)/d).im = height d w - height d z from fun w => map_sub (height d) w z,sub_pos]

theorem right_side (hd : d ≠ 0) : Side C z d (-(d*I)) ↔ ∃ w ∈ C, height d w < height d z := by
  unfold Side
  rw [neg_div,neg_im,mul_comm d I,mul_div_cancel_right₀ _ hd,I_im]
  simp only [mul_neg_one,neg_pos,show ∀ w : ℂ, ((w-z)/d).im = height d w - height d z from fun w => map_sub (height d) w z,sub_neg]

structure Face (C : Set ℂ) (z d : ℂ) : Prop where
  mem : z ∈ C
  low : ∀ w ∈ C, height d z ≤ height d w
  other : ∃ w ∈ C, w ≠ z ∧ height d w = height d z

theorem Ray.other (h : Ray C z d) (hd : d ≠ 0) :
    ∃ w ∈ C, w ≠ z ∧ height d w = height d z := by
  obtain ⟨_,a,ha,h⟩ := h
  exact ⟨_,h,by simpa using smul_ne_zero ha.ne' hd,height_line ..⟩

theorem jump_face {K : Set (Set ℂ)} (hf : K.Finite) (hk : ∀ C ∈ K, Cell C)
    (hd : d ≠ 0) (hj : jump (⋃₀ K) z d ≠ 0) : ∃ C ∈ K, Face C z d ∨ Face C z (-d) := by
  have h : ¬(Touch (⋃₀ K) z d (d*I) ↔ Touch (⋃₀ K) z d (-(d*I))) := fun h => hj (by rw [jump,h,sub_self])
  rw [touch_sUnion hf,touch_sUnion hf] at h
  by_cases he : ∃ C ∈ K, Touch C z d (-(d*I))
  case neg =>
    obtain ⟨C,hc,h⟩ := not_not.mp (fun h' => he ((not_iff.mp h).mp h'))
    have hb := (hk C hc).body
    have hr := h.ray hb.closed
    refine ⟨C,hc,.inl ⟨hr.1,fun w hw => le_of_not_gt fun h' => he ?_,hr.other hd⟩⟩
    exact ⟨C,hc,(touch_iff hb (right_ne hd)).mpr ⟨hr,(right_side hd).mpr ⟨w,hw,h'⟩⟩⟩
  · have h' := (not_iff.mp h).mpr he
    obtain ⟨C,hc,h⟩ := he
    have hb := (hk C hc).body
    have hr := h.ray hb.closed
    obtain ⟨v,hv,hv',hvh⟩ := hr.other hd
    refine ⟨C,hc,.inr ⟨hr.1,fun w hw => ?_,v,hv,hv',by simp [hvh]⟩⟩
    rw [height_neg,height_neg,neg_le_neg_iff]
    exact le_of_not_gt fun hh => h' ⟨C,hc,(touch_iff hb (left_ne hd)).mpr
      ⟨hr,(left_side hd).mpr ⟨w,hw,hh⟩⟩⟩

/-- A supporting line cuts a convex hull in the hull of the vertices on that line. -/
theorem cut_hull {f : ℂ →ₗ[ℝ] ℝ} {b : ℝ} (hv : ∀ w ∈ V, b ≤ f w)
    (hz : z ∈ convexHull ℝ V) (he : f z = b) : z ∈ convexHull ℝ {w ∈ V | f w = b} := by
  let H := convexHull ℝ {w ∈ V | f w = b}
  let S := {w | b ≤ f w ∧ (f w = b → w ∈ H)}
  have hV : V ⊆ S := fun w hw => ⟨hv w hw,fun e => subset_convexHull ℝ _ ⟨hw,e⟩⟩
  have hc : Convex ℝ S := by
    rintro u ⟨hu,hu'⟩ v ⟨hv,hv'⟩ a c ha hc he
    rcases ha.eq_or_lt with h|ha
    · subst a; simp only [zero_add] at he; subst c; simpa using (show v ∈ S from ⟨hv,hv'⟩)
    rcases hc.eq_or_lt with h|hc
    · subst c; simp only [add_zero] at he; subst a; simpa using (show u ∈ S from ⟨hu,hu'⟩)
    have heq : f (a • u + c • v) = b + a*(f u-b) + c*(f v-b) := by
      simp only [map_add,map_smul,smul_eq_mul]; linear_combination b*he
    have ha' := mul_nonneg ha.le (sub_nonneg.mpr hu)
    have hc' := mul_nonneg hc.le (sub_nonneg.mpr hv)
    simp only [S,mem_ofPred_eq,heq,add_assoc]
    refine ⟨le_add_of_nonneg_right (add_nonneg ha' hc'),fun h => ?_⟩
    obtain ⟨he₁,he₂⟩ := (add_eq_zero_iff_of_nonneg ha' hc').mp (add_left_cancel (h.trans (add_zero b).symm))
    exact convex_convexHull ℝ _ (hu' (sub_eq_zero.mp ((mul_eq_zero.mp he₁).resolve_left ha.ne')))
      (hv' (sub_eq_zero.mp ((mul_eq_zero.mp he₂).resolve_left hc.ne'))) ha.le hc.le he
  exact (convexHull_min hV hc hz).2 he

theorem Face.vertices (h : Face (convexHull ℝ V) z d) :
    ∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ height d x = height d z ∧ height d y = height d z := by
  let U := {x ∈ V | height d x = height d z}
  have hs : ¬ U.Subsingleton := by
    intro hs
    obtain ⟨w,hw,hne,he⟩ := h.other
    have hl := fun x hx => h.low x (subset_convexHull ℝ V hx)
    have ht : convexHull ℝ U ⊆ U := convexHull_min (Subset.refl _) hs.convex
    exact hne (hs (ht (cut_hull hl hw he)) (ht (cut_hull hl h.mem rfl)))
  obtain ⟨x,hx,y,hy,hne⟩ := not_subsingleton_iff.mp hs
  exact ⟨x,hx.1,y,hy.1,hne,hx.2,hy.2⟩

end RegThree
