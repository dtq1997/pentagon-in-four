import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Combination

/-! Plane lemmas adapted from pentagon-in-four/Pentagon/Geometry.lean.
Only general Euclidean geometry is needed by OddFour. The centroid uses
the affine identity; density off a line uses coordinate directions. -/

namespace Pentagon

/-- The standard 2-dimensional real Euclidean plane `ℝ²` with `L²` Euclidean metric and topology. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

@[ext]
theorem Plane.ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

@[simp] theorem plane_vec_zero (x y : ℝ) : (!₂[x, y] : Plane) 0 = x := rfl
@[simp] theorem plane_vec_one (x y : ℝ) : (!₂[x, y] : Plane) 1 = y := rfl
@[simp] theorem vec2_zero (x y : ℝ) : (![x, y] : Fin 2 → ℝ) 0 = x := rfl
@[simp] theorem vec2_one (x y : ℝ) : (![x, y] : Fin 2 → ℝ) 1 = y := rfl

@[simp] theorem plane_zero_apply (i : Fin 2) : (0 : Plane) i = 0 := rfl
@[simp] theorem plane_add_apply (p q : Plane) (i : Fin 2) : (p + q) i = p i + q i := rfl
@[simp] theorem plane_sub_apply (p q : Plane) (i : Fin 2) : (p - q) i = p i - q i := rfl
@[simp] theorem plane_neg_apply (p : Plane) (i : Fin 2) : (-p) i = -p i := rfl
@[simp] theorem plane_smul_apply (c : ℝ) (p : Plane) (i : Fin 2) : (c • p) i = c * p i := rfl

theorem plane_continuous_coord (i : Fin 2) : Continuous (fun p : Plane => p i) :=
  (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ))

theorem plane_norm_sq (p : Plane) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem plane_dist_sq (p q : Plane) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, plane_norm_sq]
  rfl

/-- Canonical `ℝ`-linear isometric equivalence `ℂ ≃ₗᵢ[ℝ] Plane` (`z ↦ (z.re, z.im)`). -/
noncomputable def complexToPlane : ℂ ≃ₗᵢ[ℝ] Plane where
  toFun z := !₂[z.re, z.im]
  map_add' z w := by apply Plane.ext <;> simp
  map_smul' r z := by apply Plane.ext <;> simp
  invFun p := ⟨p 0, p 1⟩
  left_inv z := Complex.ext rfl rfl
  right_inv p := by apply Plane.ext <;> rfl
  norm_map' z := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    dsimp
    rw [plane_norm_sq, Complex.sq_norm, Complex.normSq_apply]
    dsimp
    ring

@[simp] theorem complexToPlane_apply_zero (z : ℂ) : complexToPlane z 0 = z.re := rfl
@[simp] theorem complexToPlane_apply_one (z : ℂ) : complexToPlane z 1 = z.im := rfl

/-- Standard 2D determinant `(u₀ v₁ - u₁ v₀)` on `Plane`. -/
def planeDet (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Signed 2D orientation determinant `det(b - a, c - a)` on `Plane`. -/
def planeSide (a b c : Plane) : ℝ :=
  planeDet (b - a) (c - a)

theorem continuous_planeSide (a b : Plane) : Continuous (fun x : Plane => planeSide a b x) := by
  unfold planeSide planeDet
  have hc0 := plane_continuous_coord 0
  have hc1 := plane_continuous_coord 1
  exact (continuous_const.mul (hc1.sub continuous_const)).sub
    (continuous_const.mul (hc0.sub continuous_const))

theorem planeSide_anticomm (a b x : Plane) :
    planeSide b a x = -planeSide a b x := by
  simp only [planeSide, planeDet, plane_sub_apply]
  ring

theorem planeSide_cycle (a b c : Plane) :
    planeSide a b c = planeSide b c a := by
  simp only [planeSide, planeDet, plane_sub_apply]
  ring

theorem planeSide_self_left (a b : Plane) : planeSide a b a = 0 := by
  simp [planeSide, planeDet]

theorem planeSide_self_right (a b : Plane) : planeSide a b b = 0 := by
  simp only [planeSide, planeDet, plane_sub_apply]
  ring

/-- Orthogonal rotation of `Plane` counterclockwise by angle `θ` around the origin. -/
noncomputable def linearRotate (θ : ℝ) : Plane ≃ₗᵢ[ℝ] Plane where
  toFun p := !₂[Real.cos θ * p 0 - Real.sin θ * p 1, Real.sin θ * p 0 + Real.cos θ * p 1]
  map_add' p q := by apply Plane.ext <;> simp <;> ring
  map_smul' r p := by apply Plane.ext <;> simp <;> ring
  invFun p := !₂[Real.cos θ * p 0 + Real.sin θ * p 1, -Real.sin θ * p 0 + Real.cos θ * p 1]
  left_inv p := by
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    apply Plane.ext
    · simp; linear_combination (p 0) * hcs
    · simp; linear_combination (p 1) * hcs
  right_inv p := by
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    apply Plane.ext
    · simp; linear_combination (p 0) * hcs
    · simp; linear_combination (p 1) * hcs
  norm_map' p := by
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    dsimp
    rw [plane_norm_sq, plane_norm_sq]
    dsimp
    linear_combination (p 0 ^ 2 + p 1 ^ 2) * hcs

@[simp]
theorem linearRotate_apply_zero (θ : ℝ) (p : Plane) :
    linearRotate θ p 0 = Real.cos θ * p 0 - Real.sin θ * p 1 := rfl

@[simp]
theorem linearRotate_apply_one (θ : ℝ) (p : Plane) :
    linearRotate θ p 1 = Real.sin θ * p 0 + Real.cos θ * p 1 := rfl

theorem linearRotate_add (θ₁ θ₂ : ℝ) (p : Plane) :
    linearRotate θ₁ (linearRotate θ₂ p) = linearRotate (θ₁ + θ₂) p := by
  apply Plane.ext <;> simp [Real.cos_add, Real.sin_add] <;> ring

/-- Reflection across the symmetry axis `(x, y) ↦ (x, -y)`. -/
noncomputable def reflectLinear : Plane ≃ₗᵢ[ℝ] Plane where
  toFun p := !₂[p 0, -p 1]
  map_add' p q := by
    apply Plane.ext
    · simp
    · simp; ring
  map_smul' r p := by
    apply Plane.ext
    · simp
    · simp
  invFun p := !₂[p 0, -p 1]
  left_inv p := by apply Plane.ext <;> simp
  right_inv p := by apply Plane.ext <;> simp
  norm_map' p := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    dsimp
    rw [plane_norm_sq, plane_norm_sq]
    dsimp
    ring

noncomputable def reflectAffine : Plane ≃ᵃⁱ[ℝ] Plane :=
  reflectLinear.toAffineIsometryEquiv

/-- Euclidean reflection isometry `(x, y) ↦ (x, -y)`. -/
noncomputable def reflectIsometry : Plane ≃ᵢ Plane :=
  reflectAffine.toIsometryEquiv

@[simp] theorem reflectIsometry_apply_zero (p : Plane) : reflectIsometry p 0 = p 0 := rfl
@[simp] theorem reflectIsometry_apply_one (p : Plane) : reflectIsometry p 1 = -p 1 := rfl

theorem reflectIsometry_involutive (p : Plane) :
    reflectIsometry (reflectIsometry p) = p := by
  apply Plane.ext <;> simp

/-- Closed convex polygon region in `Plane` spanned by a finite list of vertices. -/
def closedPolygon (pts : List Plane) : Set Plane :=
  convexHull ℝ {p | p ∈ pts}

theorem isCompact_closedPolygon (pts : List Plane) : IsCompact (closedPolygon pts) := by
  unfold closedPolygon
  have hfin : ({p | p ∈ pts} : Set Plane).Finite := by
    simp
  exact hfin.isCompact_convexHull ℝ

theorem isClosed_closedPolygon (pts : List Plane) : IsClosed (closedPolygon pts) :=
  (isCompact_closedPolygon pts).isClosed

theorem planeSide_affine_comb3 (A B p₀ p₁ p₂ : Plane) (c₀ c₁ c₂ : ℝ)
    (hsum : c₀ + c₁ + c₂ = 1) :
    planeSide A B (c₀ • p₀ + c₁ • p₁ + c₂ • p₂) =
      c₀ * planeSide A B p₀ + c₁ * planeSide A B p₁ + c₂ * planeSide A B p₂ := by
  have hc2 : c₂ = 1 - c₀ - c₁ := by linarith
  subst hc2
  simp only [planeSide, planeDet, plane_sub_apply, plane_add_apply, plane_smul_apply]
  ring

theorem planeSide_nonneg_on_convexHull {S : Set Plane} (A B : Plane)
    (hS : ∀ p ∈ S, 0 ≤ planeSide A B p) :
    ∀ x ∈ convexHull ℝ S, 0 ≤ planeSide A B x := by
  have hconv : Convex ℝ {x : Plane | 0 ≤ planeSide A B x} := by
    intro x hx y hy a b ha hb hab
    change 0 ≤ planeSide A B x at hx
    change 0 ≤ planeSide A B y at hy
    change 0 ≤ planeSide A B (a • x + b • y)
    have he := planeSide_affine_comb3 A B x y x a b 0 (by rwa [add_zero])
    simp only [zero_smul,zero_mul,add_zero] at he
    rw [he]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  exact fun _ hx => convexHull_min (fun p hp => hS p hp) hconv hx

theorem cramer_weights_sum (p₀ p₁ p₂ x : Plane) :
    planeSide p₁ p₂ x + planeSide p₂ p₀ x + planeSide p₀ p₁ x = planeSide p₀ p₁ p₂ := by
  simp only [planeSide, planeDet, plane_sub_apply]
  ring

theorem cramer_weights_comb (p₀ p₁ p₂ x : Plane) :
    planeSide p₁ p₂ x • p₀ + planeSide p₂ p₀ x • p₁ + planeSide p₀ p₁ x • p₂ =
      planeSide p₀ p₁ p₂ • x := by
  apply Plane.ext <;>
    simp only [planeSide, planeDet, plane_sub_apply, plane_add_apply, plane_smul_apply] <;>
    ring

theorem mem_convexHull_of_nonneg_weights3 {S : Set Plane} {p₀ p₁ p₂ x : Plane}
    (hp₀ : p₀ ∈ S) (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S)
    {w₀ w₁ w₂ W : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hW : 0 < W) (hsum : w₀ + w₁ + w₂ = W)
    (hcomb : w₀ • p₀ + w₁ • p₁ + w₂ • p₂ = W • x) :
    x ∈ convexHull ℝ S := by
  let w : Fin 3 → ℝ := ![w₀,w₁,w₂]
  let p : Fin 3 → Plane := ![p₀,p₁,p₂]
  have hw : ∑ i, w i = W := by simpa [w,Fin.sum_univ_succ,add_assoc] using hsum
  have he : ∑ i, w i • p i = W • x := by simpa [w,p,Fin.sum_univ_succ,add_assoc] using hcomb
  have hm := (convex_convexHull ℝ S).centerMass_mem (t := Finset.univ) (w := w) (z := p)
    (by intro i _; fin_cases i <;> assumption) (hw.symm ▸ hW)
    (by intro i _; apply subset_convexHull ℝ S; fin_cases i <;> assumption)
  simpa only [Finset.centerMass,hw,he,inv_smul_smul₀ hW.ne'] using hm

theorem mem_convexHull_of_triangle_sides {S : Set Plane} {p₀ p₁ p₂ x : Plane}
    (hp₀ : p₀ ∈ S) (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S)
    (hΔ : 0 < planeSide p₀ p₁ p₂)
    (h0 : 0 ≤ planeSide p₁ p₂ x) (h1 : 0 ≤ planeSide p₂ p₀ x) (h2 : 0 ≤ planeSide p₀ p₁ x) :
    x ∈ convexHull ℝ S :=
  mem_convexHull_of_nonneg_weights3 hp₀ hp₁ hp₂ h0 h1 h2 hΔ
    (cramer_weights_sum p₀ p₁ p₂ x) (cramer_weights_comb p₀ p₁ p₂ x)

theorem nonempty_interior_of_triangle {S : Set Plane} {p₀ p₁ p₂ : Plane}
    (hp₀ : p₀ ∈ S) (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S)
    (hΔ : 0 < planeSide p₀ p₁ p₂) :
    (interior (convexHull ℝ S)).Nonempty := by
  let U : Set Plane :=
    {x | 0 < planeSide p₁ p₂ x} ∩ ({x | 0 < planeSide p₂ p₀ x} ∩ {x | 0 < planeSide p₀ p₁ x})
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (continuous_planeSide p₁ p₂)).inter
      ((isOpen_lt continuous_const (continuous_planeSide p₂ p₀)).inter
        (isOpen_lt continuous_const (continuous_planeSide p₀ p₁)))
  have hU_sub : U ⊆ convexHull ℝ S := by
    rintro x ⟨hx0, hx1, hx2⟩
    exact mem_convexHull_of_triangle_sides hp₀ hp₁ hp₂ hΔ
      ( le_of_lt hx0 ) ( le_of_lt hx1 ) ( le_of_lt hx2 )
  let g : Plane := (1 / 3 : ℝ) • p₀ + (1 / 3 : ℝ) • p₁ + (1 / 3 : ℝ) • p₂
  have hg : g ∈ U := by
    have hg' (a b : Plane) := planeSide_affine_comb3 a b p₀ p₁ p₂ (1/3) (1/3) (1/3) (by norm_num)
    have h₁ : 0 < planeSide p₁ p₂ p₀ := (planeSide_cycle _ _ _) ▸ hΔ
    have h₂ : 0 < planeSide p₂ p₀ p₁ := (planeSide_cycle _ _ _) ▸ h₁
    change 0 < planeSide p₁ p₂ g ∧ 0 < planeSide p₂ p₀ g ∧ 0 < planeSide p₀ p₁ g
    simp only [g,hg',planeSide_self_left,planeSide_self_right,mul_zero,add_zero,zero_add]
    exact ⟨mul_pos (by norm_num) h₁,mul_pos (by norm_num) h₂,mul_pos (by norm_num) hΔ⟩
  exact ⟨g, mem_interior.mpr ⟨U, hU_sub, hU_open, hg⟩⟩

/-- Every nonempty open set in `Plane` remains open and nonempty after removing one proper line. -/
theorem open_inter_compl_line_nonempty {V : Set Plane} (hV : IsOpen V) (hne : V.Nonempty)
    {A B : Plane} (hAB : A ≠ B) :
    IsOpen (V ∩ {y : Plane | planeSide A B y ≠ 0}) ∧
      (V ∩ {y : Plane | planeSide A B y ≠ 0}).Nonempty := by
  have hopen_line : IsOpen {y : Plane | planeSide A B y ≠ 0} :=
    isOpen_ne_fun (continuous_planeSide A B) continuous_const
  refine ⟨hV.inter hopen_line, ?_⟩
  rcases hne with ⟨x₀, hx₀⟩
  by_contra h
  have hz (x : Plane) (hx : x ∈ V) : planeSide A B x = 0 :=
    Classical.byContradiction fun he => h ⟨x,hx,he⟩
  have perp (v : Plane) : planeDet (B-A) v = 0 := by
    have hc : Continuous (fun t : ℝ => x₀ + t • v) := by fun_prop
    have ht : ∀ᶠ t : ℝ in nhds 0, x₀ + t • v ∈ V :=
      hc.continuousAt (hV.mem_nhds (by simpa using hx₀))
    obtain ⟨t,hv,ht'⟩ := ((ht.filter_mono nhdsWithin_le_nhds).and
      (show ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < t from self_mem_nhdsWithin)).exists
    apply (mul_eq_zero.mp (show t * planeDet (B-A) v = 0 from ?_)).resolve_left ht'.ne'
    have hs := hz _ hv
    have h₀ := hz _ hx₀
    simp only [planeSide,planeDet,plane_sub_apply,plane_add_apply,plane_smul_apply] at hs h₀ ⊢
    linear_combination hs - h₀
  apply hAB
  apply Plane.ext
  · symm; simpa [planeDet,sub_eq_zero] using perp !₂[0,1]
  · simpa [planeDet,sub_eq_zero] using perp !₂[1,0]

/-- Every nonempty open set in `Plane` contains a point avoiding any finite list of proper lines. -/
theorem exists_mem_open_avoiding_lines :
    ∀ (lines : List (Plane × Plane)),
      (∀ l ∈ lines, l.1 ≠ l.2) →
      ∀ {U : Set Plane}, IsOpen U → U.Nonempty →
      ∃ y ∈ U, ∀ l ∈ lines, planeSide l.1 l.2 y ≠ 0
  | [], _, U, _, ⟨y, hy⟩ => ⟨y, hy, fun _ h => nomatch h⟩
  | (A, B) :: rest, hproper, U, hU, hne => by
      have hAB : A ≠ B := hproper (A, B) List.mem_cons_self
      have hrest : ∀ l ∈ rest, l.1 ≠ l.2 :=
        fun l hl => hproper l (List.mem_cons_of_mem _ hl)
      obtain ⟨hU', hne'⟩ := open_inter_compl_line_nonempty hU hne hAB
      obtain ⟨y, ⟨hyU, hyAB⟩, hyrest⟩ := exists_mem_open_avoiding_lines rest hrest hU' hne'
      refine ⟨y, hyU, ?_⟩
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hmem
      · exact hyAB
      · exact hyrest l hmem

end Pentagon
