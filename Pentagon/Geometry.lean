import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Topology
import Pentagon.Algebra

/-!
# Real Euclidean Plane Geometry, Concrete Regular Pentagon, and Euclidean Isometries

This module connects the exact `ℤ[τ]` cyclotomic coordinates to the standard 2D real Euclidean
plane `Plane = EuclideanSpace ℝ (Fin 2)` (and `ℂ`), characterizes the concrete unit regular
pentagon and the four Euclidean rigid motions (`partIsometry` / `demoStopIsometry`), and proves
the convex polygon, barycentric triangle, interior, and line-avoidance lemmas used by the
certificate verifier.
-/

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

/-- Real Euclidean coordinate embedding of `w = (p, q)` representing `(p + q ζ) / 8`,
matching both `verify.py` and `demo.html`. -/
noncomputable def evalPoint (w : QPoint) : Plane :=
  !₂[(evalZTau w.p + evalZTau w.q * (tau / 2)) / 8,
     (evalZTau w.q * Real.sin (2 * Real.pi / 5)) / 8]

/-- Primitive fifth root of unity `ζ = exp(2πi / 5) ∈ ℂ`. -/
noncomputable def zeta5 : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 5)

theorem zeta5_re : zeta5.re = tau / 2 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I / 5 = ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [zeta5, h, Complex.exp_ofReal_mul_I_re, cos_two_pi_div_five]

theorem zeta5_im : zeta5.im = Real.sin (2 * Real.pi / 5) := by
  have h : 2 * (Real.pi : ℂ) * Complex.I / 5 = ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [zeta5, h, Complex.exp_ofReal_mul_I_im]

/-- `evalPoint` agrees identically with `((a + b τ) + (c + d τ) ζ) / 8` in `ℂ`. -/
theorem evalPoint_eq_complexToPlane (w : QPoint) :
    evalPoint w =
      complexToPlane (((evalZTau w.p : ℂ) + (evalZTau w.q : ℂ) * zeta5) / 8) := by
  apply Plane.ext
  · simp [evalPoint, zeta5_re]
  · simp [evalPoint, zeta5_im]

@[simp]
theorem evalPoint_zero : evalPoint 0 = 0 := by
  apply Plane.ext <;> simp [evalPoint]

theorem evalPoint_add (u v : QPoint) : evalPoint (u + v) = evalPoint u + evalPoint v := by
  apply Plane.ext <;> simp [evalPoint, map_add] <;> ring

theorem evalPoint_sub (u v : QPoint) : evalPoint (u - v) = evalPoint u - evalPoint v := by
  apply Plane.ext <;> simp [evalPoint, map_sub] <;> ring

theorem evalPoint_smul_ztau (c : ZTau) (u : QPoint) :
    evalPoint (c • u) = evalZTau c • evalPoint u := by
  apply Plane.ext <;> simp [evalPoint, map_mul] <;> ring

theorem evalPoint_smul_int (n : Int) (u : QPoint) :
    evalPoint (n • u) = (n : ℝ) • evalPoint u := by
  apply Plane.ext <;> simp [evalPoint, map_mul] <;> ring

theorem evalPoint_injective : Function.Injective evalPoint := by
  intro u v h
  have h0 : evalPoint u 0 = evalPoint v 0 := congr_arg (fun p => p 0) h
  have h1 : evalPoint u 1 = evalPoint v 1 := congr_arg (fun p => p 1) h
  simp only [evalPoint, plane_vec_zero, plane_vec_one] at h0 h1
  have hs : Real.sin (2 * Real.pi / 5) ≠ 0 := sin_two_pi_div_five_pos.ne'
  have hqR : evalZTau u.q = evalZTau v.q := by
    have : evalZTau u.q * Real.sin (2 * Real.pi / 5) =
        evalZTau v.q * Real.sin (2 * Real.pi / 5) := by linarith
    exact mul_right_cancel₀ hs this
  rw [hqR] at h0
  have hpR : evalZTau u.p = evalZTau v.p := by linarith
  exact QPoint.ext (evalZTau_injective hpR) (evalZTau_injective hqR)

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

theorem planeDet_evalPoint (u v : QPoint) :
    planeDet (evalPoint u) (evalPoint v) =
      (Real.sin (2 * Real.pi / 5) / 64) * evalZTau (qDet u v) := by
  simp only [planeDet, evalPoint, plane_vec_zero, plane_vec_one, qDet, map_sub, map_mul]
  ring

theorem planeSide_evalPoint (a b c : QPoint) :
    planeSide (evalPoint a) (evalPoint b) (evalPoint c) =
      (Real.sin (2 * Real.pi / 5) / 64) * evalZTau (qSide a b c) := by
  rw [planeSide, ← evalPoint_sub, ← evalPoint_sub, planeDet_evalPoint, qSide]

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

theorem planeSide_evalPoint_pos {a b c : QPoint} (h : (qSide a b c).isPos = true) :
    0 < planeSide (evalPoint a) (evalPoint b) (evalPoint c) := by
  rw [planeSide_evalPoint]
  exact mul_pos (div_pos sin_two_pi_div_five_pos (by norm_num)) (evalZTau_pos_of_isPos h)

theorem planeSide_evalPoint_nonneg {a b c : QPoint} (h : (qSide a b c).isNonneg = true) :
    0 ≤ planeSide (evalPoint a) (evalPoint b) (evalPoint c) := by
  rw [planeSide_evalPoint]
  exact mul_nonneg (div_pos sin_two_pi_div_five_pos (by norm_num)).le
    (evalZTau_nonneg_of_isNonneg h)

theorem planeSide_evalPoint_eq_zero {a b c : QPoint} (h : qSide a b c = 0) :
    planeSide (evalPoint a) (evalPoint b) (evalPoint c) = 0 := by
  rw [planeSide_evalPoint, h, map_zero, mul_zero]

/-! ### Orthogonal Rotations, Reflections, and the Concrete Regular Pentagon -/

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

/-- Counterclockwise rotation by `2π / 5` (`72°`) around the origin. -/
noncomputable def pentagonRotation : Plane ≃ₗᵢ[ℝ] Plane :=
  linearRotate (2 * Real.pi / 5)

private theorem evalZTau_def (x : ZTau) : evalZTau x = (x.a : ℝ) + (x.b : ℝ) * tau := rfl

theorem pentagonRotation_evalPoint (w : QPoint) :
    pentagonRotation (evalPoint w) = evalPoint (qRotate w) := by
  have hsin_sq : Real.sin (2 * Real.pi / 5) ^ 2 = 1 - (tau / 2) ^ 2 := by
    have h := Real.cos_sq_add_sin_sq (2 * Real.pi / 5)
    rw [cos_two_pi_div_five] at h
    linarith
  apply Plane.ext
  · simp only [pentagonRotation, linearRotate_apply_zero, evalPoint, qRotate,
      plane_vec_zero, vec2_zero, vec2_one, cos_two_pi_div_five, evalZTau_def,
      Int.cast_neg, Int.cast_add, Int.cast_sub]
    linear_combination
      -(((w.q.a : ℝ) + (w.q.b : ℝ) * tau) / 8) * hsin_sq +
      ((w.q.b : ℝ) * tau / 16) * tau_sq
  · simp only [pentagonRotation, linearRotate_apply_one, evalPoint, qRotate,
      plane_vec_one, vec2_zero, vec2_one, cos_two_pi_div_five, evalZTau_def,
      Int.cast_neg, Int.cast_add, Int.cast_sub]
    linear_combination (Real.sin (2 * Real.pi / 5) / 8) * (w.q.b : ℝ) * tau_sq

/-- The 5 vertices `(cos(2πk/5), sin(2πk/5))` of the unit regular pentagon in `Plane`. -/
noncomputable def pentagonVertex (k : Fin 5) : Plane :=
  !₂[Real.cos (2 * Real.pi * (k.val : ℝ) / 5), Real.sin (2 * Real.pi * (k.val : ℝ) / 5)]

/-- The concrete closed regular pentagon in `Plane`, defined as the convex hull of its 5 vertices. -/
noncomputable def regularPentagon : Set Plane :=
  convexHull ℝ (Set.range pentagonVertex)

theorem linearRotate_cos_sin (θ α : ℝ) :
    linearRotate θ !₂[Real.cos α, Real.sin α] = !₂[Real.cos (θ + α), Real.sin (θ + α)] := by
  apply Plane.ext
  · simp [Real.cos_add]
  · simp [Real.sin_add]

theorem evalPoint_qPentagon (k : Fin 5) : evalPoint (qPentagon k) = pentagonVertex k := by
  have hiter : ∀ n : Nat,
      evalPoint (iterRotate n (QPoint.mk4 8 0 0 0)) =
        !₂[Real.cos (2 * Real.pi * (n : ℝ) / 5), Real.sin (2 * Real.pi * (n : ℝ) / 5)] := by
    intro n
    induction n with
    | zero =>
      apply Plane.ext <;> simp [iterRotate, evalPoint, QPoint.mk4]
    | succ n ih =>
      dsimp only [iterRotate]
      rw [← pentagonRotation_evalPoint, ih]
      unfold pentagonRotation
      rw [linearRotate_cos_sin]
      have hangle : 2 * Real.pi / 5 + 2 * Real.pi * (n : ℝ) / 5 =
          2 * Real.pi * ((n + 1 : Nat) : ℝ) / 5 := by push_cast; ring
      rw [hangle]
  exact hiter k.val

theorem pentagonRotation_pentagonVertex (k : Fin 5) :
    pentagonRotation (pentagonVertex k) = pentagonVertex (k + 1) := by
  unfold pentagonRotation pentagonVertex
  rw [linearRotate_cos_sin]
  fin_cases k
  · apply Plane.ext <;> simp
  · apply Plane.ext <;> (simp; congr 1; ring)
  · apply Plane.ext <;> (simp; congr 1; ring)
  · apply Plane.ext <;> (simp; congr 1; ring)
  · apply Plane.ext
    · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd, Fin.val_zero, CharP.cast_eq_zero,
        mul_zero, zero_div, Real.cos_zero, Nat.cast_ofNat, vec2_zero]
      have h : 2 * Real.pi / 5 + 2 * Real.pi * 4 / 5 = 2 * Real.pi := by ring
      rw [h, Real.cos_two_pi]
    · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd, Fin.val_zero, CharP.cast_eq_zero,
        mul_zero, zero_div, Real.sin_zero, Nat.cast_ofNat, vec2_one]
      have h : 2 * Real.pi / 5 + 2 * Real.pi * 4 / 5 = 2 * Real.pi := by ring
      rw [h, Real.sin_two_pi]

theorem image_pentagonRotation_regularPentagon :
    pentagonRotation '' regularPentagon = regularPentagon := by
  unfold regularPentagon
  change ⇑pentagonRotation.toLinearEquiv.toLinearMap '' convexHull ℝ (Set.range pentagonVertex) = _
  rw [LinearMap.image_convexHull]
  congr 1
  ext p
  simp only [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨k + 1, (pentagonRotation_pentagonVertex k).symm⟩
  · rintro ⟨k, rfl⟩
    refine ⟨pentagonVertex (k - 1), ⟨k - 1, rfl⟩, ?_⟩
    rw [pentagonRotation_pentagonVertex, sub_add_cancel]

theorem pentagonVertex_injective : Function.Injective pentagonVertex := by
  intro i j hij
  rw [← evalPoint_qPentagon i, ← evalPoint_qPentagon j] at hij
  have hq : qPentagon i = qPentagon j := evalPoint_injective hij
  clear hij
  revert i j hq
  decide

theorem dist_pentagonVertex_zero (k : Fin 5) : dist (pentagonVertex k) 0 = 1 := by
  refine (sq_eq_sq₀ dist_nonneg zero_le_one).mp ?_
  rw [plane_dist_sq]
  simp only [pentagonVertex, plane_vec_zero, plane_vec_one, plane_zero_apply, sub_zero, one_pow]
  exact Real.cos_sq_add_sin_sq _

/-- Side length `2 sin(π / 5)` of the concrete unit regular pentagon. -/
noncomputable def pentagonSideLength : ℝ :=
  2 * Real.sin (Real.pi / 5)

theorem pentagonSideLength_pos : 0 < pentagonSideLength := by
  unfold pentagonSideLength
  linarith [sin_pi_div_five_pos]

theorem dist_pentagonVertex_succ (k : Fin 5) :
    dist (pentagonVertex (k + 1)) (pentagonVertex k) = pentagonSideLength := by
  have h0 : dist (pentagonVertex 1) (pentagonVertex 0) = pentagonSideLength := by
    refine (sq_eq_sq₀ dist_nonneg pentagonSideLength_pos.le).mp ?_
    rw [plane_dist_sq]
    simp only [pentagonVertex, Fin.val_one, Nat.cast_one, mul_one, Fin.val_zero,
      CharP.cast_eq_zero, mul_zero, zero_div, Real.cos_zero, Real.sin_zero,
      plane_vec_zero, plane_vec_one, sub_zero, pentagonSideLength]
    have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi / 5)
    have h2 : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
    have hc2 : Real.cos (2 * Real.pi / 5) = 1 - 2 * Real.sin (Real.pi / 5) ^ 2 := by
      rw [h2, Real.cos_two_mul']
      have hcs1 := Real.cos_sq_add_sin_sq (Real.pi / 5)
      linarith
    nlinarith
  have step : ∀ j : Fin 5,
      dist (pentagonVertex (j + 1 + 1)) (pentagonVertex (j + 1)) =
        dist (pentagonVertex (j + 1)) (pentagonVertex j) := by
    intro j
    rw [← pentagonRotation_pentagonVertex (j + 1), ← pentagonRotation_pentagonVertex j]
    exact pentagonRotation.isometry.dist_eq _ _
  fin_cases k
  · exact h0
  · simpa using (step 0).trans h0
  · simpa using (step 1).trans ((step 0).trans h0)
  · simpa using (step 2).trans ((step 1).trans ((step 0).trans h0))
  · simpa using (step 3).trans ((step 2).trans ((step 1).trans ((step 0).trans h0)))

/-- Diagonal length `2 sin(2π / 5)` of the concrete unit regular pentagon. -/
noncomputable def pentagonDiagonalLength : ℝ :=
  2 * Real.sin (2 * Real.pi / 5)

theorem dist_pentagonVertex_add_two (k : Fin 5) :
    dist (pentagonVertex (k + 2)) (pentagonVertex k) = pentagonDiagonalLength := by
  have h0 : dist (pentagonVertex 2) (pentagonVertex 0) = pentagonDiagonalLength := by
    refine (sq_eq_sq₀ dist_nonneg (by unfold pentagonDiagonalLength; linarith [sin_two_pi_div_five_pos])).mp ?_
    rw [plane_dist_sq]
    simp only [pentagonVertex, Fin.val_two, Nat.cast_ofNat, Fin.val_zero,
      CharP.cast_eq_zero, mul_zero, zero_div, Real.cos_zero, Real.sin_zero,
      plane_vec_zero, plane_vec_one, sub_zero, pentagonDiagonalLength]
    have hang : 2 * Real.pi * 2 / 5 = 2 * (2 * Real.pi / 5) := by ring
    rw [hang, Real.cos_two_mul', Real.sin_two_mul]
    have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi / 5)
    nlinarith
  have step : ∀ j : Fin 5,
      dist (pentagonVertex (j + 1 + 2)) (pentagonVertex (j + 1)) =
        dist (pentagonVertex (j + 2)) (pentagonVertex j) := by
    intro j
    have hj : j + 1 + 2 = (j + 2) + 1 := by abel
    rw [hj, ← pentagonRotation_pentagonVertex (j + 2), ← pentagonRotation_pentagonVertex j]
    exact pentagonRotation.isometry.dist_eq _ _
  fin_cases k
  · exact h0
  · simpa using (step 0).trans h0
  · simpa using (step 1).trans ((step 0).trans h0)
  · simpa using (step 2).trans ((step 1).trans ((step 0).trans h0))
  · simpa using (step 3).trans ((step 2).trans ((step 1).trans ((step 0).trans h0)))

theorem isCompact_regularPentagon : IsCompact regularPentagon :=
  (Set.finite_range pentagonVertex).isCompact_convexHull ℝ

theorem isClosed_regularPentagon : IsClosed regularPentagon :=
  isCompact_regularPentagon.isClosed

/-! ### The Four Euclidean Rigid Motions (Matching `verify.py` and `demo.html`) -/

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

theorem reflect_evalPoint (w : QPoint) :
    reflectAffine (evalPoint w) = evalPoint (qReflect w) := by
  apply Plane.ext
  · simp only [reflectAffine, LinearIsometryEquiv.coe_toAffineIsometryEquiv, reflectLinear,
      LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      evalPoint, qReflect, vec2_zero, evalZTau_def,
      Int.cast_add, Int.cast_sub, Int.cast_neg]
    linear_combination ((w.q.b : ℝ) / 8) * tau_sq
  · simp only [reflectAffine, LinearIsometryEquiv.coe_toAffineIsometryEquiv, reflectLinear,
      LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      evalPoint, qReflect, vec2_one, evalZTau_def, Int.cast_neg]
    ring

/-- The rotation center `A = ((1 + cos(4π/5)) / 4, sin(4π/5) / 4)` from `demo.html` & `verify.py`. -/
noncomputable def turnCenter : Plane :=
  !₂[(1 + Real.cos (4 * Real.pi / 5)) / 4, Real.sin (4 * Real.pi / 5) / 4]

theorem turnCenter_eq_evalPoint : turnCenter = evalPoint qCentre := by
  apply Plane.ext
  · simp only [turnCenter, evalPoint, qCentre, QPoint.mk4, plane_vec_zero,
      cos_four_pi_div_five, evalZTau_mk, Int.cast_zero, Int.cast_ofNat]
    ring
  · simp only [turnCenter, evalPoint, qCentre, QPoint.mk4, plane_vec_one,
      sin_four_pi_div_five, evalZTau_mk, Int.cast_zero, Int.cast_ofNat]
    ring

/-- Affine Euclidean isometry rotating counterclockwise by `4π / 5` (`144°`) around `turnCenter`. -/
noncomputable def turnAffine : Plane ≃ᵃⁱ[ℝ] Plane :=
  (AffineIsometryEquiv.vaddConst ℝ turnCenter).symm.trans
    ((linearRotate (4 * Real.pi / 5)).toAffineIsometryEquiv.trans
      (AffineIsometryEquiv.vaddConst ℝ turnCenter))

/-- Euclidean rotation isometry by `4π / 5` around `turnCenter`. -/
noncomputable def turnIsometry : Plane ≃ᵢ Plane :=
  turnAffine.toIsometryEquiv

theorem turnAffine_apply (p : Plane) :
    turnAffine p = turnCenter + linearRotate (4 * Real.pi / 5) (p - turnCenter) := by
  simp [turnAffine, vadd_eq_add, vsub_eq_sub, add_comm]

theorem turnIsometry_coords (p : Plane) :
    turnIsometry p =
      !₂[turnCenter 0 + Real.cos (4 * Real.pi / 5) * (p 0 - turnCenter 0) -
           Real.sin (4 * Real.pi / 5) * (p 1 - turnCenter 1),
         turnCenter 1 + Real.sin (4 * Real.pi / 5) * (p 0 - turnCenter 0) +
           Real.cos (4 * Real.pi / 5) * (p 1 - turnCenter 1)] := by
  change turnAffine p = _
  rw [turnAffine_apply]
  apply Plane.ext <;> simp <;> ring

theorem turn_evalPoint (w : QPoint) :
    turnAffine (evalPoint w) = evalPoint (qTurn w) := by
  rw [turnAffine_apply, turnCenter_eq_evalPoint]
  have h4 : 4 * Real.pi / 5 = 2 * Real.pi / 5 + 2 * Real.pi / 5 := by ring
  rw [h4, ← linearRotate_add]
  change evalPoint qCentre + pentagonRotation (pentagonRotation (evalPoint w - evalPoint qCentre)) =
    evalPoint (qTurn w)
  rw [← evalPoint_sub, pentagonRotation_evalPoint, pentagonRotation_evalPoint, ← evalPoint_add]
  rfl

/-- Conjugate rotation center `conj(A) = reflectIsometry turnCenter` for the return motion
from Violet (`demoPart 3`) back to Coral (`demoPart 0`). -/
noncomputable def returnTurnCenter : Plane :=
  reflectIsometry turnCenter

/-- Affine Euclidean isometry rotating counterclockwise by `4π / 5` (`144°`) around
`returnTurnCenter = reflectIsometry turnCenter`. -/
noncomputable def returnTurnAffine : Plane ≃ᵃⁱ[ℝ] Plane :=
  (AffineIsometryEquiv.vaddConst ℝ returnTurnCenter).symm.trans
    ((linearRotate (4 * Real.pi / 5)).toAffineIsometryEquiv.trans
      (AffineIsometryEquiv.vaddConst ℝ returnTurnCenter))

/-- Euclidean rotation isometry counterclockwise by `4π / 5` around `reflectIsometry turnCenter`. -/
noncomputable def returnTurnIsometry : Plane ≃ᵢ Plane :=
  returnTurnAffine.toIsometryEquiv

theorem returnTurnAffine_apply (p : Plane) :
    returnTurnAffine p = returnTurnCenter + linearRotate (4 * Real.pi / 5) (p - returnTurnCenter) := by
  simp [returnTurnAffine, vadd_eq_add, vsub_eq_sub, add_comm]

theorem returnTurnIsometry_coords (p : Plane) :
    returnTurnIsometry p =
      !₂[returnTurnCenter 0 + Real.cos (4 * Real.pi / 5) * (p 0 - returnTurnCenter 0) -
           Real.sin (4 * Real.pi / 5) * (p 1 - returnTurnCenter 1),
         returnTurnCenter 1 + Real.sin (4 * Real.pi / 5) * (p 0 - returnTurnCenter 0) +
           Real.cos (4 * Real.pi / 5) * (p 1 - returnTurnCenter 1)] := by
  change returnTurnAffine p = _
  rw [returnTurnAffine_apply]
  apply Plane.ext <;> simp <;> ring

theorem reflectIsometry_involutive (p : Plane) :
    reflectIsometry (reflectIsometry p) = p := by
  apply Plane.ext <;> simp

/-- `returnTurnIsometry` (rotation by `+4π/5` around `conj(A)`) equals `F ∘ R⁻¹ ∘ F`,
where `F = reflectIsometry` and `R = turnIsometry`. -/
theorem returnTurnIsometry_eq_conj :
    returnTurnIsometry =
      reflectIsometry.trans (turnIsometry.symm.trans reflectIsometry) := by
  ext p : 1
  simp only [IsometryEquiv.trans_apply]
  have hcheck : turnIsometry (reflectIsometry (returnTurnIsometry p)) = reflectIsometry p := by
    have hcs := Real.cos_sq_add_sin_sq (4 * Real.pi / 5)
    rw [returnTurnIsometry_coords, turnIsometry_coords]
    apply Plane.ext
    · simp only [returnTurnCenter, reflectIsometry_apply_zero, reflectIsometry_apply_one,
        vec2_zero, vec2_one]
      linear_combination (p 0 - turnCenter 0) * hcs
    · simp only [returnTurnCenter, reflectIsometry_apply_zero, reflectIsometry_apply_one,
        vec2_zero, vec2_one]
      linear_combination -(p 1 + turnCenter 1) * hcs
  have h1 : reflectIsometry (returnTurnIsometry p) = turnIsometry.symm (reflectIsometry p) := by
    simpa using congr_arg turnIsometry.symm hcheck
  have h2 := congr_arg reflectIsometry h1
  rwa [reflectIsometry_involutive] at h2

/-- The four affine Euclidean isometries generating the 4 congruent parts (`verify.py` order). -/
noncomputable def partAffineIsometry (i : Fin 4) : Plane ≃ᵃⁱ[ℝ] Plane :=
  match i with
  | ⟨0, _⟩ => AffineIsometryEquiv.refl ℝ Plane
  | ⟨1, _⟩ => turnAffine
  | ⟨2, _⟩ => reflectAffine
  | ⟨3, _⟩ => turnAffine.trans reflectAffine

/-- The four Euclidean metric isometries `Plane ≃ᵢ Plane` generating the 4 congruent parts. -/
noncomputable def partIsometry (i : Fin 4) : Plane ≃ᵢ Plane :=
  (partAffineIsometry i).toIsometryEquiv

theorem partAffineIsometry_evalPoint (i : Fin 4) (w : QPoint) :
    partAffineIsometry i (evalPoint w) = evalPoint (qTransform i w) := by
  fin_cases i
  · rfl
  · exact turn_evalPoint w
  · exact reflect_evalPoint w
  · change reflectAffine (turnAffine (evalPoint w)) = evalPoint (qReflect (qTurn w))
    rw [turn_evalPoint, reflect_evalPoint]

theorem partIsometry_evalPoint (i : Fin 4) (w : QPoint) :
    partIsometry i (evalPoint w) = evalPoint (qTransform i w) :=
  partAffineIsometry_evalPoint i w

/-- The four slider stops `t = 0, 1, 2, 3` (Coral, Turquoise, Gold, Violet) in `demo.html`. -/
noncomputable def demoStopAffineIsometry (t : Fin 4) : Plane ≃ᵃⁱ[ℝ] Plane :=
  match t with
  | ⟨0, _⟩ => reflectAffine
  | ⟨1, _⟩ => AffineIsometryEquiv.refl ℝ Plane
  | ⟨2, _⟩ => turnAffine
  | ⟨3, _⟩ => turnAffine.trans reflectAffine

noncomputable def demoStopIsometry (t : Fin 4) : Plane ≃ᵢ Plane :=
  (demoStopAffineIsometry t).toIsometryEquiv

/-- Permutation mapping `demo.html` stop index `t ∈ {0,1,2,3}` to `partIsometry` index `i`. -/
def demoToPartIndex : Fin 4 ≃ Fin 4 where
  toFun
    | ⟨0, _⟩ => 2
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 3
  invFun
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 0
    | ⟨3, _⟩ => 3
  left_inv t := by fin_cases t <;> rfl
  right_inv i := by fin_cases i <;> rfl

theorem demoStopIsometry_eq_partIsometry (t : Fin 4) :
    demoStopIsometry t = partIsometry (demoToPartIndex t) := by
  fin_cases t <;> rfl

/-! ### Closed Polygons, Triangle Barycentric Coordinates, Interiors, and Line Avoidance -/

/-- Closed convex polygon region in `Plane` spanned by a finite list of vertices. -/
def closedPolygon (pts : List Plane) : Set Plane :=
  convexHull ℝ {p | p ∈ pts}

noncomputable def evalPoly (pts : List QPoint) : List Plane :=
  pts.map evalPoint

theorem closedPolygon_reverse (pts : List Plane) :
    closedPolygon pts.reverse = closedPolygon pts := by
  unfold closedPolygon
  congr 1
  ext p
  simp

theorem image_affine_closedPolygon (e : Plane ≃ᵃⁱ[ℝ] Plane) (pts : List Plane) :
    e '' closedPolygon pts = closedPolygon (pts.map e) := by
  unfold closedPolygon
  change ⇑e.toAffineEquiv.toAffineMap '' convexHull ℝ {p | p ∈ pts} = _
  rw [AffineMap.image_convexHull]
  congr 1
  ext p
  simp

theorem isCompact_closedPolygon (pts : List Plane) : IsCompact (closedPolygon pts) := by
  unfold closedPolygon
  have hfin : ({p | p ∈ pts} : Set Plane).Finite := by
    simp
  exact hfin.isCompact_convexHull ℝ

theorem isClosed_closedPolygon (pts : List Plane) : IsClosed (closedPolygon pts) :=
  (isCompact_closedPolygon pts).isClosed

theorem planeSide_nonneg_on_convexHull {S : Set Plane} (A B : Plane)
    (hS : ∀ p ∈ S, 0 ≤ planeSide A B p) :
    ∀ x ∈ convexHull ℝ S, 0 ≤ planeSide A B x := by
  have hconv : Convex ℝ {x : Plane | 0 ≤ planeSide A B x} := by
    intro x hx y hy a b ha hb hab
    change 0 ≤ planeSide A B x at hx
    change 0 ≤ planeSide A B y at hy
    change 0 ≤ planeSide A B (a • x + b • y)
    have hb' : b = 1 - a := by linarith
    have hlin : planeSide A B (a • x + b • y) = a * planeSide A B x + b * planeSide A B y := by
      subst hb'
      simp only [planeSide, planeDet, plane_sub_apply, plane_add_apply, plane_smul_apply]
      ring
    rw [hlin]
    positivity
  exact fun x hx => convexHull_min (fun p hp => hS p hp) hconv hx

theorem planeSide_affine_comb3 (A B p₀ p₁ p₂ : Plane) (c₀ c₁ c₂ : ℝ)
    (hsum : c₀ + c₁ + c₂ = 1) :
    planeSide A B (c₀ • p₀ + c₁ • p₁ + c₂ • p₂) =
      c₀ * planeSide A B p₀ + c₁ * planeSide A B p₁ + c₂ * planeSide A B p₂ := by
  have hc2 : c₂ = 1 - c₀ - c₁ := by linarith
  subst hc2
  simp only [planeSide, planeDet, plane_sub_apply, plane_add_apply, plane_smul_apply]
  ring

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
  have hc := convex_convexHull ℝ S
  have h0S : p₀ ∈ convexHull ℝ S := subset_convexHull ℝ S hp₀
  have h1S : p₁ ∈ convexHull ℝ S := subset_convexHull ℝ S hp₁
  have h2S : p₂ ∈ convexHull ℝ S := subset_convexHull ℝ S hp₂
  have hx_eq : x = (w₀ / W) • p₀ + (w₁ / W) • p₁ + (w₂ / W) • p₂ := by
    have hW0 : W ≠ 0 := hW.ne'
    have := congr_arg (fun v : Plane => W⁻¹ • v) hcomb
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hW0, one_smul] at this
    simpa [div_eq_inv_mul] using this.symm
  by_cases h12 : w₁ + w₂ = 0
  · have hw1_0 : w₁ = 0 := by linarith
    have hw2_0 : w₂ = 0 := by linarith
    have hw0_W : w₀ = W := by linarith
    simpa [hx_eq, hw1_0, hw2_0, hw0_W, hW.ne'] using h0S
  · have h12_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
    set q := (w₁ / (w₁ + w₂)) • p₁ + (w₂ / (w₁ + w₂)) • p₂
    have hq : q ∈ convexHull ℝ S := by
      refine hc h1S h2S (div_nonneg hw₁ h12_pos.le) (div_nonneg hw₂ h12_pos.le) ?_
      rw [← add_div, div_self h12_pos.ne']
    have hx_q : x = (w₀ / W) • p₀ + ((w₁ + w₂) / W) • q := by
      rw [hx_eq]
      dsimp only [q]
      rw [smul_add, smul_smul, smul_smul]
      have h1 : (w₁ + w₂) / W * (w₁ / (w₁ + w₂)) = w₁ / W := by
        field_simp [hW.ne', h12_pos.ne']
      have h2 : (w₁ + w₂) / W * (w₂ / (w₁ + w₂)) = w₂ / W := by
        field_simp [hW.ne', h12_pos.ne']
      rw [h1, h2, add_assoc]
    rw [hx_q]
    refine hc h0S hq (div_nonneg hw₀ hW.le) (div_nonneg h12_pos.le hW.le) ?_
    rw [← add_div, ← add_assoc, hsum, div_self hW.ne']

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
    have h0 : planeSide p₁ p₂ g = planeSide p₀ p₁ p₂ / 3 := by
      dsimp only [g]; simp only [planeSide, planeDet, plane_sub_apply, plane_add_apply, plane_smul_apply]; ring
    have h1 : planeSide p₂ p₀ g = planeSide p₀ p₁ p₂ / 3 := by
      dsimp only [g]; simp only [planeSide, planeDet, plane_sub_apply, plane_add_apply, plane_smul_apply]; ring
    have h2 : planeSide p₀ p₁ g = planeSide p₀ p₁ p₂ / 3 := by
      dsimp only [g]; simp only [planeSide, planeDet, plane_sub_apply, plane_add_apply, plane_smul_apply]; ring
    refine ⟨?_, ?_, ?_⟩
    · change 0 < planeSide p₁ p₂ g; linarith
    · change 0 < planeSide p₂ p₀ g; linarith
    · change 0 < planeSide p₀ p₁ g; linarith
  exact ⟨g, mem_interior.mpr ⟨U, hU_sub, hU_open, hg⟩⟩

theorem nonempty_interior_regularPentagon : (interior regularPentagon).Nonempty := by
  unfold regularPentagon
  have h0 : pentagonVertex 0 ∈ Set.range pentagonVertex := ⟨0, rfl⟩
  have h1 : pentagonVertex 1 ∈ Set.range pentagonVertex := ⟨1, rfl⟩
  have h2 : pentagonVertex 2 ∈ Set.range pentagonVertex := ⟨2, rfl⟩
  refine nonempty_interior_of_triangle h0 h1 h2 ?_
  rw [← evalPoint_qPentagon 0, ← evalPoint_qPentagon 1, ← evalPoint_qPentagon 2]
  exact planeSide_evalPoint_pos (by decide)

/-- Alignment identity: if `planeSide A B u = 0` and `d • (v - u) = n • (B - A)`,
then `d * planeSide u v x = n * planeSide A B x` for every `x : Plane`. -/
theorem planeSide_edge_align {A B u v : Plane} {d n : ℝ}
    (hcol : planeSide A B u = 0)
    (hvec : d • (v - u) = n • (B - A)) (x : Plane) :
    d * planeSide u v x = n * planeSide A B x := by
  have hv0 : d * (v 0 - u 0) = n * (B 0 - A 0) := by
    simpa using congr_arg (fun p : Plane => p 0) hvec
  have hv1 : d * (v 1 - u 1) = n * (B 1 - A 1) := by
    simpa using congr_arg (fun p : Plane => p 1) hvec
  simp only [planeSide, planeDet, plane_sub_apply] at hcol ⊢
  calc d * ((v 0 - u 0) * (x 1 - u 1) - (v 1 - u 1) * (x 0 - u 0))
      = (d * (v 0 - u 0)) * (x 1 - u 1) - (d * (v 1 - u 1)) * (x 0 - u 0) := by ring
    _ = (n * (B 0 - A 0)) * (x 1 - u 1) - (n * (B 1 - A 1)) * (x 0 - u 0) := by rw [hv0, hv1]
    _ = n * ((B 0 - A 0) * (x 1 - A 1) - (B 1 - A 1) * (x 0 - A 0)) -
        n * ((B 0 - A 0) * (u 1 - A 1) - (B 1 - A 1) * (u 0 - A 0)) := by ring
    _ = n * ((B 0 - A 0) * (x 1 - A 1) - (B 1 - A 1) * (x 0 - A 0)) := by rw [hcol]; ring

/-- Every nonempty open set in `Plane` remains open and nonempty after removing one proper line. -/
theorem open_inter_compl_line_nonempty {V : Set Plane} (hV : IsOpen V) (hne : V.Nonempty)
    {A B : Plane} (hAB : A ≠ B) :
    IsOpen (V ∩ {y : Plane | planeSide A B y ≠ 0}) ∧
      (V ∩ {y : Plane | planeSide A B y ≠ 0}).Nonempty := by
  have hopen_line : IsOpen {y : Plane | planeSide A B y ≠ 0} :=
    isOpen_ne_fun (continuous_planeSide A B) continuous_const
  refine ⟨hV.inter hopen_line, ?_⟩
  rcases hne with ⟨x₀, hx₀⟩
  by_cases hx0_line : planeSide A B x₀ = 0
  · rcases Metric.isOpen_iff.mp hV x₀ hx₀ with ⟨ε, hε, hball⟩
    let n : Plane := !₂[-(B 1 - A 1), B 0 - A 0]
    have hn_sq : ‖n‖ ^ 2 = (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 := by
      rw [plane_norm_sq]; dsimp [n]; ring
    have hn_pos : 0 < ‖n‖ := by
      by_contra hle
      have hn0 : ‖n‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg n)
      have hsq0 : (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 = 0 := by
        rw [← hn_sq, hn0]; norm_num
      have h0 : B 0 = A 0 := by nlinarith
      have h1 : B 1 = A 1 := by nlinarith
      exact hAB (Plane.ext h0.symm h1.symm)
    let t : ℝ := (ε / 2) / ‖n‖
    let y : Plane := x₀ + t • n
    have hy_ball : y ∈ Metric.ball x₀ ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : y - x₀ = t • n := add_sub_cancel_left x₀ (t • n)
      rw [hsub, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hn_pos.le)]
      change (ε / 2) / ‖n‖ * ‖n‖ < ε
      rw [div_mul_cancel₀ _ hn_pos.ne']
      linarith
    have hy_side : planeSide A B y ≠ 0 := by
      have hval : planeSide A B y = planeSide A B x₀ + t * ‖n‖ ^ 2 := by
        rw [hn_sq]
        dsimp [y, n]
        simp only [planeSide, planeDet, plane_sub_apply, plane_add_apply, plane_smul_apply,
          vec2_zero, vec2_one]
        ring
      rw [hval, hx0_line, zero_add]
      have ht_pos : 0 < t := div_pos (by linarith) hn_pos
      exact (mul_pos ht_pos (sq_pos_of_pos hn_pos)).ne'
    exact ⟨y, hball hy_ball, hy_side⟩
  · exact ⟨x₀, hx₀, hx0_line⟩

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
