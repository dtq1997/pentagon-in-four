module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import RegThree.Trace
public import RegThree.Endpoint

@[expose] public section

noncomputable section
/-! Project along the translation directions. We only need to rule out roots
of order prime to three other than ±1 in the third cyclotomic field. -/
namespace RegThree
open Complex IntermediateField
open scoped ComplexConjugate

def ω : ℂ := exp (2 * Real.pi * I / (3:ℕ))

private theorem primitive : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by decide)

def eis := IntermediateField.adjoin ℚ ({ω} : Set ℂ)

private theorem cube {z : ℂ} (h : z^3 = 1) : z ∈ eis := by
  obtain ⟨j,_,rfl⟩ := primitive.eq_pow_of_pow_eq_one h
  exact pow_mem (mem_adjoin_simple_self ℚ ω) _

theorem sixth_mem {z : ℂ} (h : z^6 = 1) : z ∈ eis := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (z^3)^2 = 1^2 by rw [← pow_mul,one_pow]; exact h) with he|he
  · exact cube he
  · exact neg_mem_iff.mp (cube (z := -z) (by rw [Odd.neg_pow (by decide : Odd 3),he,neg_neg]))

private theorem eis_conj {z : ℂ} (hz : z ∈ eis) : conj z ∈ eis := by
  let f := Complex.conjAe.toAlgHom.restrictScalars ℚ
  have h : eis ≤ eis.comap f := adjoin_simple_le_iff.mpr (show conj ω ∈ eis from
    cube (by rw [← map_pow,primitive.pow_eq_one,map_one]))
  exact h hz

/-- The real part is rational on the span of the powers of `ω`. -/
private theorem rational_re {z : ℂ} (hz : z ∈ eis) : ∃ q : ℚ, (q:ℝ) = z.re := by
  have hi : IsIntegral ℚ ω := IsIntegral.of_pow (by decide : 0 < 3)
    (by rw [primitive.pow_eq_one]; exact isIntegral_one)
  change z ∈ (IntermediateField.adjoin ℚ {ω}).toSubalgebra.toSubmodule at hz
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic, Algebra.adjoin_eq_span,
    ← Submonoid.powers_eq_closure] at hz
  induction hz using Submodule.span_induction with
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b, by simp [ha,hb]⟩
  | smul a x _ hx =>
    obtain ⟨b,hb⟩ := hx
    exact ⟨a*b, by simp [Rat.smul_def,hb]⟩
  | mem x hx =>
    obtain ⟨k,rfl⟩ := (Submonoid.mem_powers_iff x ω).mp hx
    have h : (ω^k)^3 = 1 := by rw [← pow_mul,mul_comm,pow_mul,primitive.pow_eq_one,one_pow]
    by_cases he : ω^k = 1
    · exact ⟨1,by simp [he]⟩
    have hc : conj (ω^k) = (ω^k)^2 := by
      rw [← inv_eq_conj (norm_eq_one_of_pow_eq_one h (by decide))]
      exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact h)
    have hs : 1 + ω^k + (ω^k)^2 = 0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr he); linear_combination h
    rw [← hc,add_assoc,add_conj] at hs
    refine ⟨-1/2, ?_⟩
    have ht := congrArg Complex.re hs
    push_cast; simp only [add_re,one_re,ofReal_re,zero_re] at ht; linarith

/-- Twisting by `ω` forces the order to be divisible by three, so the
fourth-root alternative in the rational trace test cannot occur. -/
private theorem root_sq {z : ℂ} {n : ℕ} (hn : 0 < n) (h3 : ¬3 ∣ n) (hz : z ∈ eis) (h : z^n = 1) : z^2 = 1 := by
  obtain ⟨q,hq⟩ := rational_re (mul_mem (show ω ∈ eis from mem_adjoin_simple_self ℚ ω) hz)
  have hp : (ω*z)^(3*n) = 1 := by
    rw [mul_pow,pow_mul,primitive.pow_eq_one,mul_comm 3 n,pow_mul,h,one_pow,one_pow,one_mul]
  have h4 : (ω*z)^4 ≠ 1 := by
    intro he
    apply h3
    have hw : ω^(4*n) = 1 := by
      have hz' : z^(4*n) = 1 := by rw [mul_comm,pow_mul,h,one_pow]
      rw [← mul_one (ω^(4*n)),← hz',← mul_pow,pow_mul,he,one_pow,hz']
    exact (Nat.prime_three.dvd_mul.mp (primitive.dvd_of_pow_eq_one _ hw)).resolve_left (by decide)
  have h6 := rational_root (by omega : 0 < 3*n) hp hq h4
  rw [mul_pow,show ω^6 = 1 by rw [show 6 = 3*2 by rfl,pow_mul,primitive.pow_eq_one,one_pow],one_mul] at h6
  have hne : ¬3 ∣ orderOf z := fun e => h3 (e.trans (orderOf_dvd_of_pow_eq_one h))
  exact orderOf_dvd_iff_pow_eq_one.mp ((Nat.prime_three.coprime_iff_not_dvd.mpr hne).symm.dvd_of_dvd_mul_left
    (orderOf_dvd_of_pow_eq_one h6))

def mesh (t : ℂ) : Submodule ℚ ℂ := eis.toSubalgebra.toSubmodule.map (LinearMap.mulRight ℚ t)

theorem mesh_ratio {x y t : ℂ} (hx : x ∈ mesh t) (hy : y ∈ mesh t) (h : y ≠ 0) : x/y ∈ eis := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  change a*t / (b*t) ∈ eis
  rw [mul_div_mul_right _ _ (right_ne_zero_of_mul (show b*t ≠ 0 from h))]
  exact div_mem ha hb
end RegThree

/-! Only the first four sides are needed, in either parity. -/
namespace RegThree
open Complex Finset
open scoped ComplexConjugate

theorem chord_axis {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : x ≠ y) :
    axis (x-y) = -x*y := by
  have hx' : x ≠ 0 := norm_ne_zero_iff.mp (hx ▸ one_ne_zero : ‖x‖ ≠ 0)
  have hy' : y ≠ 0 := norm_ne_zero_iff.mp (hy ▸ one_ne_zero : ‖y‖ ≠ 0)
  rw [axis,div_eq_iff ((map_ne_zero (starRingEnd ℂ)).mpr (sub_ne_zero.mpr h)),
    map_sub,← inv_eq_conj hx,← inv_eq_conj hy]
  field_simp; ring

variable {n : ℕ} {r : ℂ}

/-- `c` absorbs twice the offset of the centre in the odd case. -/
theorem four_sides (hn : 5 ≤ n) (h3 : ¬3 ∣ n) (hr : IsPrimitiveRoot r n) (c t : ℂ)
    (he : ∀ j : ℕ, r^(j+1)-r^j ∈ mesh t ∨ c + (r^j+r^(j+1)) ∈ mesh t) : False := by
  classical
  let v := fun j : ℕ => r^j
  have hv (j) : v j ≠ 0 := pow_ne_zero _ (hr.ne_zero (by omega))
  have hu (j) : ‖v j‖ = 1 := by
    rw [show v j = r^j from rfl,Complex.norm_pow,norm_eq_one_of_pow_eq_one hr.pow_eq_one (by omega),one_pow]
  have hp (j) : (v j)^n = 1 := by dsimp [v]; rw [← pow_mul,mul_comm,pow_mul,hr.pow_eq_one,one_pow]
  have eqv {i j : ℕ} (hi : i ∈ range 4) (hj : j ∈ range 4) (h : v i = v j) : i = j :=
    four_axes hn h3 hr hi hj (congrArg axis h)
  have same {i j : ℕ} (hi : i ∈ range 4) (hj : j ∈ range 4) (h : v i/v j ∈ eis) : i = j := by
    have hh := root_sq (by omega : 0 < n) h3 h (by rw [div_pow,hp,hp,div_one])
    apply four_axes hn h3 hr hi hj
    change axis (v i) = axis (v j)
    rwa [axis_unit (hu i),axis_unit (hu j),← div_eq_one_iff_eq (pow_ne_zero 2 (hv j)),← div_pow]
  let s := (range 4).filter fun i => v i * (r-1) ∈ mesh t
  have hs : s.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    have hne := sub_ne_zero.mpr (hr.ne_one (by omega))
    apply same hi hj
    simpa only [mul_div_mul_right _ _ hne] using mesh_ratio hi' hj' (mul_ne_zero (hv j) hne)
  let S := range 4 \ s
  have hS : 2 < S.card := by
    change 2 < (range 4 \ s).card
    have sub : s ⊆ range 4 := filter_subset _ _
    rw [card_sdiff_of_subset sub,card_range]; omega
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := two_lt_card.mp hS
  have mem {i} (hi : i ∈ S) : c + v i*(1+r) ∈ mesh t := by
    obtain ⟨hr',hs'⟩ := mem_sdiff.mp hi
    have hnot : v i*(r-1) ∉ mesh t := fun h => hs' (mem_filter.mpr ⟨hr',h⟩)
    rw [mul_sub,mul_one] at hnot
    rw [mul_add,mul_one]
    simpa only [pow_succ,v] using (he i).resolve_left hnot
  have sub {i} (hi : i ∈ S) : (v i - v k)*(1+r) ∈ mesh t := by
    rw [sub_mul,← add_sub_add_left_eq_sub (v i*(1+r)) (v k*(1+r)) c]
    exact (mesh t).sub_mem (mem hi) (mem hk)
  have hc : 1+r ≠ 0 := by
    intro h
    have h' := eq_neg_of_add_eq_zero_right h
    exact hr.pow_ne_one_of_pos_of_lt (l := 2) (by decide) (by omega) (by rw [h']; norm_num)
  have hi' := (mem_sdiff.mp hi).1
  have hj' := (mem_sdiff.mp hj).1
  have hk' := (mem_sdiff.mp hk).1
  have h1 := mt (eqv hi' hk') hik
  have h2 := mt (eqv hj' hk') hjk
  have hrat := mesh_ratio (sub hi) (sub hj) (mul_ne_zero (sub_ne_zero.mpr h2) hc)
  rw [mul_div_mul_right _ _ hc] at hrat
  have hd : axis ((v i-v k)/(v j-v k)) ∈ eis := div_mem hrat (eis_conj hrat)
  rw [axis_div,chord_axis (hu i) (hu k) h1,chord_axis (hu j) (hu k) h2,
    mul_div_mul_right _ _ (hv k),neg_div_neg_eq] at hd
  exact hij (same hi' hj' hd)
end RegThree

/-! A quadratic moment on a rational quotient replaces endpoint orbit matching. -/
namespace RegThree
open AddMonoidAlgebra

def quad (p : ℂ →ₗ[ℚ] ℂ) : Mass →+ ℂ :=
  (Finsupp.liftAddHom (fun z => (AddMonoidHom.mulLeft (p z ^ 2)).comp
    (Int.castRingHom ℂ).toAddMonoidHom)).comp coeffAddEquiv.toAddMonoidHom

@[simp] theorem quad_single (p : ℂ →ₗ[ℚ] ℂ) (v : ℂ) (a : ℤ) :
    quad p (single v a) = p v ^ 2 * a := by
  simp [quad]

@[simp] theorem quad_X (p : ℂ →ₗ[ℚ] ℂ) (v : ℂ) : quad p (X v) = p v ^ 2 := by simp [X]

theorem quad_shift {p : ℂ →ₗ[ℚ] ℂ} {v : ℂ} (h : p v = 0) (f : Mass) :
    quad p (X v * f) = quad p f := by
  induction f using induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add,map_add,hx,hy,map_add]
  | single z a => simp [X,single_mul_single,h]

variable {n : ℕ} {r o t : ℂ}

theorem quad_sign (p : ℂ →ₗ[ℚ] ℂ) (j : ℕ) :
    quad p (row n r o j (-1)) = quad p (row n r o j 1) := by
  simp only [row,hit,neg_neg,one_pow,ite_true,neg_mul,one_mul,edge,opp,sub_mul,X_mul,map_add,map_sub,quad_X,map_neg]
  have h (a b : ℂ) : (-a + b)^2 = (a + -b)^2 := by rw [← neg_sq (a + -b),neg_add,neg_neg]
  split <;> simp only [X_mul,mul_zero,map_zero,quad_X,map_add,map_neg,← neg_add,neg_sq,h]
  all_goals rw [add_comm]

theorem quad_obstruction (hn : 5 ≤ n) (h3 : ¬3 ∣ n) (hr : IsPrimitiveRoot r n)
    (he : ∀ p : ℂ →ₗ[ℚ] ℂ, p.ker = mesh t → ∀ j, quad p (row n r o j 1) = 0) : False := by
  obtain ⟨U,hU⟩ := (mesh t).exists_isCompl
  let p := U.projection (mesh t) hU.symm
  have hk : p.ker = mesh t := Submodule.ker_projection hU.symm
  apply four_sides hn h3 hr (if (-1:ℂ)^n = 1 then 0 else o+o) t
  intro j
  rw [← hk,LinearMap.mem_ker,LinearMap.mem_ker,← mul_eq_zero]
  have h := he p hk j
  simp only [row,hit,one_pow,ite_true,one_mul,edge,opp,sub_mul,X_mul,map_add,map_sub,quad_X] at h
  split_ifs at h ⊢ <;> simp only [sub_mul,X_mul,mul_zero,map_zero,map_add,map_sub,map_neg,quad_X] at h ⊢
  · linear_combination h/2
  · linear_combination h
end RegThree
