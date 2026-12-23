import Pentagon.Plane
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

theorem planeDet_evalPoint (u v : QPoint) :
    planeDet (evalPoint u) (evalPoint v) =
      (Real.sin (2 * Real.pi / 5) / 64) * evalZTau (qDet u v) := by
  simp only [planeDet, evalPoint, plane_vec_zero, plane_vec_one, qDet, map_sub, map_mul]
  ring

theorem planeSide_evalPoint (a b c : QPoint) :
    planeSide (evalPoint a) (evalPoint b) (evalPoint c) =
      (Real.sin (2 * Real.pi / 5) / 64) * evalZTau (qSide a b c) := by
  rw [planeSide, ← evalPoint_sub, ← evalPoint_sub, planeDet_evalPoint, qSide]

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
  simp only [LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv, Set.mem_image, Set.mem_range]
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


end Pentagon
