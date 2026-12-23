import OddFour.Turn

/-! `finite.md`, lines 19–29 and 55–68. Vertex coordinates, left support
line and invariance under rotations about the origin. -/
noncomputable section
open Complex Pentagon Set
open scoped ComplexConjugate
namespace OddFour
variable {n : ℕ}

def alpha (n : ℕ) : ℝ := Real.pi / n

def root (n : ℕ) := exp (2 * (Real.pi : ℂ) * I / n)

theorem root_pow (n k : ℕ) : root n ^ k = exp ((2 * Real.pi * k / n : ℝ) * (I : ℂ)) := by
  rw [root,← exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem vertex_root (i : Fin n) : vertex n i = complexToPlane (root n ^ i.val) := by
  rw [root_pow]
  apply Pentagon.Plane.ext <;> simp only [plane_vec_zero,plane_vec_one,complexToPlane_apply_zero,complexToPlane_apply_one,vertex,exp_ofReal_mul_I_re,exp_ofReal_mul_I_im]

theorem root_vertex (hn : 0 < n) {z : ℂ} (hz : z ^ n = 1) : complexToPlane z ∈ range (vertex n) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨i,hi,he⟩ := (isPrimitiveRoot_exp n hn.ne').eq_pow_of_pow_eq_one hz
  exact ⟨⟨i,hi⟩,(vertex_root _).trans (congrArg complexToPlane he)⟩

theorem angle_eq (hn : 5 ≤ n) : angle n = Real.pi - alpha n := by
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold angle alpha
  field_simp

theorem alpha_bounds (hn : 5 ≤ n) : 0 < alpha n ∧ alpha n < Real.pi/2 := by
  have h : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have h₀ : (0 : ℝ) < n := by linarith
  exact ⟨div_pos Real.pi_pos h₀,(div_lt_iff₀ h₀).mpr (by nlinarith [Real.pi_pos])⟩

theorem rot_parts (hn : 5 ≤ n) :
    (rot n).re = -Real.cos (alpha n) ∧ (rot n).im = Real.sin (alpha n) := by
  rw [rot_re,rot_im,angle_eq hn,Real.cos_pi_sub,Real.sin_pi_sub]
  exact ⟨rfl,rfl⟩

theorem cos_pos (hn : 5 ≤ n) : 0 < Real.cos (alpha n) := by
  obtain ⟨h,h'⟩ := alpha_bounds hn
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith,h'⟩

theorem sin_pos (hn : 5 ≤ n) : 0 < Real.sin (alpha n) := by
  obtain ⟨h,h'⟩ := alpha_bounds hn
  exact Real.sin_pos_of_pos_of_lt_pi h (by linarith)

theorem root_re (n k : ℕ) : (root n ^ k).re = Real.cos (2*Real.pi*k/n) := by
  rw [root_pow,exp_ofReal_mul_I_re]

/-- Fold the index across the real axis. -/
theorem fold_root (hn : 5 ≤ n) (i : Fin n) :
    ∃ k : ℕ, 2*k ≤ n ∧ (0 < i.val → 0 < k) ∧ (root n ^ i.val).re = Real.cos (2*Real.pi*k/n) := by
  rw [root_re]
  by_cases hi : 2*i.val ≤ n
  · exact ⟨i.val,hi,id,rfl⟩
  refine ⟨n-i.val,by omega,by omega,?_⟩
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [Nat.cast_sub i.isLt.le, show 2 * Real.pi * ((n : ℝ) - i.val) / n =
    2*Real.pi - 2*Real.pi*i.val/n by field_simp,Real.cos_two_pi_sub]

theorem left_bound (hn : 5 ≤ n) (ho : Odd n) {z : Plane} (hz : z ∈ polygon n) :
    -Real.cos (alpha n) ≤ z 0 := by
  have hlin : IsLinearMap ℝ (fun z : Plane => z 0) := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  refine convexHull_min (range_subset_iff.mpr ?_) (convex_halfSpace_ge hlin _) hz
  intro i
  change -Real.cos (alpha n) ≤ vertex n i 0
  obtain ⟨k,hk,_,he⟩ := fold_root hn i
  rw [vertex_root,complexToPlane_apply_zero,he,← Real.cos_pi_sub,← angle_eq hn]
  obtain ⟨m,hm⟩ := ho
  have h : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (angle_pos hn).2.le
  have hk' : 2*(k : ℝ) + 1 ≤ n := by exact_mod_cast (show 2*k+1 ≤ n by omega)
  unfold angle
  exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) h.le

theorem rotate_mem {z : Plane} (hz : z ∈ polygon n) {θ : ℝ}
    (hr : exp ((θ : ℂ)*I) ^ n = 1) : linearRotate θ z ∈ polygon n := by
  refine convexHull_min ?_ ((convex_convexHull ℝ (range (vertex n))).linear_preimage
    (linearRotate θ).toLinearEquiv.toLinearMap) hz
  rintro _ ⟨i,rfl⟩
  apply subset_convexHull ℝ _
  change linearRotate θ (vertex n i) ∈ range (vertex n)
  rw [vertex_root]
  have h (w : ℂ) : linearRotate θ (complexToPlane w) = complexToPlane (exp ((θ : ℂ)*I)*w) := by
    apply Pentagon.Plane.ext <;> simp [exp_ofReal_mul_I_re,exp_ofReal_mul_I_im]; ring
  rw [h]
  have hn : 0 < n := i.pos
  apply root_vertex hn
  rw [mul_pow,hr,one_mul,← pow_mul,Nat.mul_comm,pow_mul]
  exact (congrArg (fun w : ℂ => w ^ i.val) (isPrimitiveRoot_exp n hn.ne').pow_eq_one).trans
    (one_pow _)

theorem mul_rot_mem {z : ℂ} (hz : complexToPlane z ∈ polygon n)
    (hn : 5 ≤ n) (ho : Odd n) : complexToPlane (rot n * z) ∈ polygon n := by
  have h : complexToPlane (rot n * z) = linearRotate (angle n) (complexToPlane z) := by
    apply Pentagon.Plane.ext <;> simp; ring
  rw [h]
  exact rotate_mem hz (rot_primitive (by omega) ho).pow_eq_one

theorem inv_rot_mem {z : ℂ} (hz : complexToPlane z ∈ polygon n)
    (hn : 5 ≤ n) (ho : Odd n) : complexToPlane ((rot n)⁻¹ * z) ∈ polygon n := by
  have h := mul_rot_mem (z := conj z) (by rw [← reflect_complex];exact reflect_mem_polygon_iff.mpr hz) hn ho
  simpa [reflect_complex] using (reflect_mem_polygon_iff.mpr h)

end OddFour
