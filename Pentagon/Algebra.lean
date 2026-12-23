module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Pentagon.Core

@[expose] public section

/-!
# Algebraic Structure of `ℤ[τ]` and Real Trigonometric Bridge

Equips `ZTau` (from `Pentagon.Core`) with its `CommRing` instance, establishes the exact fifth-root
trigonometric identities via `Real.cos_pi_div_five`, defines the canonical ring homomorphism
`evalZTau : ZTau →+* ℝ`, and proves soundness of `ZTau.isPos`, `ZTau.isNonneg`, and injectivity
of `evalZTau`.
-/

namespace Pentagon

@[simp] theorem intNonneg_iff (x : Int) : intNonneg x = true ↔ 0 ≤ x := by
  cases x <;> simp [intNonneg]

@[simp] theorem intNonneg_false_iff (x : Int) : intNonneg x = false ↔ x < 0 := by
  cases x <;> simp [intNonneg]

@[simp] theorem intLt_iff (x y : Int) : intLt x y = true ↔ x < y := by
  cases x <;> cases y <;> simp [intLt, Nat.ble_eq] <;> omega

@[simp] theorem intEq_iff (x y : Int) : intEq x y = true ↔ x = y := by
  cases x <;> cases y <;> simp [intEq]

namespace ZTau

@[ext]
theorem ext {x y : ZTau} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

@[simp] theorem zero_a : (0 : ZTau).a = 0 := rfl
@[simp] theorem zero_b : (0 : ZTau).b = 0 := rfl
@[simp] theorem one_a : (1 : ZTau).a = 1 := rfl
@[simp] theorem one_b : (1 : ZTau).b = 0 := rfl
@[simp] theorem add_a (x y : ZTau) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : ZTau) : (x + y).b = x.b + y.b := rfl
@[simp] theorem neg_a (x : ZTau) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : ZTau) : (-x).b = -x.b := rfl
@[simp] theorem sub_a (x y : ZTau) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : ZTau) : (x - y).b = x.b - y.b := rfl
@[simp] theorem mul_a (x y : ZTau) : (x * y).a = x.a * y.a + x.b * y.b := rfl
@[simp] theorem mul_b (x y : ZTau) : (x * y).b = x.a * y.b + x.b * y.a - x.b * y.b := rfl

instance : CommRing ZTau where
  add := (· + ·)
  add_assoc x y z := by ext <;> simp <;> ring
  zero := 0
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul := nsmulRec
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg x y := by ext <;> simp <;> ring
  zsmul := zsmulRec
  neg_add_cancel x := by ext <;> simp
  add_comm x y := by ext <;> simp <;> ring
  mul := (· * ·)
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_assoc x y z := by ext <;> simp <;> ring
  one := 1
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  mul_comm x y := by ext <;> simp <;> ring
  natCast n := ⟨(n : Int), 0⟩
  natCast_zero := rfl
  natCast_succ n := by ext <;> simp
  intCast n := ⟨n, 0⟩
  intCast_ofNat _ := rfl
  intCast_negSucc _ := rfl

end ZTau

@[simp] theorem ztauEq_iff (x y : ZTau) : ztauEq x y = true ↔ x = y := by
  simp only [ztauEq, Bool.and_eq_true, intEq_iff]
  exact ⟨fun ⟨ha, hb⟩ => ZTau.ext ha hb, fun h => ⟨congr_arg ZTau.a h, congr_arg ZTau.b h⟩⟩

/-- The golden ratio conjugate `τ = (√5 - 1) / 2 = 2 cos(2π / 5)`. -/
noncomputable def tau : ℝ := (Real.sqrt 5 - 1) / 2

theorem sq_sqrt_five : Real.sqrt 5 ^ 2 = 5 :=
  Real.sq_sqrt (by norm_num)

theorem sqrt_five_pos : 0 < Real.sqrt 5 :=
  Real.sqrt_pos.mpr (by norm_num)

theorem tau_sq : tau ^ 2 = 1 - tau := by
  unfold tau
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  nlinarith

theorem cos_two_pi_div_five : Real.cos (2 * Real.pi / 5) = tau / 2 := by
  have h1 : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
  rw [h1, Real.cos_two_mul, Real.cos_pi_div_five]
  unfold tau
  have h5 : Real.sqrt 5 ^ 2 = 5 := sq_sqrt_five
  have h2 : ((1 + Real.sqrt 5) / 4) ^ 2 = (6 + 2 * Real.sqrt 5) / 16 := by
    calc ((1 + Real.sqrt 5) / 4) ^ 2
        = (1 + 2 * Real.sqrt 5 + Real.sqrt 5 ^ 2) / 16 := by ring
      _ = (6 + 2 * Real.sqrt 5) / 16 := by rw [h5]; ring
  rw [h2]
  ring

theorem sin_pi_div_five_pos : 0 < Real.sin (Real.pi / 5) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · linarith [Real.pi_pos]

theorem sin_two_pi_div_five_pos : 0 < Real.sin (2 * Real.pi / 5) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · linarith [Real.pi_pos]

theorem cos_four_pi_div_five : Real.cos (4 * Real.pi / 5) = tau ^ 2 / 2 - 1 := by
  have h1 : 4 * Real.pi / 5 = 2 * (2 * Real.pi / 5) := by ring
  rw [h1, Real.cos_two_mul, cos_two_pi_div_five]
  ring

theorem sin_four_pi_div_five :
    Real.sin (4 * Real.pi / 5) = tau * Real.sin (2 * Real.pi / 5) := by
  have h1 : 4 * Real.pi / 5 = 2 * (2 * Real.pi / 5) := by ring
  rw [h1, Real.sin_two_mul, cos_two_pi_div_five]
  ring

/-- Canonical ring homomorphism `ℤ[τ] →+* ℝ` sending `a + b τ` to `(a : ℝ) + (b : ℝ) * tau`. -/
noncomputable def evalZTau : ZTau →+* ℝ where
  toFun x := (x.a : ℝ) + (x.b : ℝ) * tau
  map_one' := by simp
  map_mul' x y := by
    simp only [ZTau.mul_a, ZTau.mul_b, Int.cast_add, Int.cast_mul, Int.cast_sub]
    linear_combination -(x.b : ℝ) * (y.b : ℝ) * tau_sq
  map_zero' := by simp
  map_add' x y := by
    simp only [ZTau.add_a, ZTau.add_b, Int.cast_add]
    ring

@[simp]
theorem evalZTau_mk (a b : Int) : evalZTau ⟨a, b⟩ = (a : ℝ) + (b : ℝ) * tau := rfl

@[simp]
theorem evalZTau_ofInt (n : Int) : evalZTau (ZTau.ofInt n) = (n : ℝ) := by
  simp [ZTau.ofInt, evalZTau_mk]

theorem two_mul_evalZTau (x : ZTau) :
    2 * evalZTau x = ((2 * x.a - x.b : Int) : ℝ) + (x.b : ℝ) * Real.sqrt 5 := by
  change 2 * ((x.a : ℝ) + (x.b : ℝ) * ((Real.sqrt 5 - 1) / 2)) = _
  push_cast
  ring

theorem evalZTau_pos_of_isPos {x : ZTau} (h : x.isPos = true) : 0 < evalZTau x := by
  dsimp only [ZTau.isPos] at h
  set u : Int := 2 * x.a - x.b
  set v : Int := x.b
  suffices h2 : 0 < 2 * evalZTau x by linarith
  rw [two_mul_evalZTau]
  change 0 < (u : ℝ) + (v : ℝ) * Real.sqrt 5
  have hs5 : 0 < Real.sqrt 5 := sqrt_five_pos
  have hsq5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  split_ifs at h with hu hv hv2
  · rw [intNonneg_iff] at hu hv
    rw [intLt_iff] at h
    have hu' : (0 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    have hv' : (0 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
    have huv : (0 : ℝ) < (u : ℝ) + (v : ℝ) := by exact_mod_cast h
    rcases eq_or_lt_of_le hv' with hv0 | hvp
    · rw [← hv0] at huv ⊢; linarith
    · have : 0 < (v : ℝ) * Real.sqrt 5 := mul_pos hvp hs5
      linarith
  · rw [intNonneg_iff] at hu
    simp only [Bool.not_eq_true, intNonneg_false_iff] at hv
    rw [intLt_iff] at h
    have hu' : (0 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    have hv' : (v : ℝ) < 0 := by exact_mod_cast hv
    have hsq : 5 * (v : ℝ) * (v : ℝ) < (u : ℝ) * (u : ℝ) := by exact_mod_cast h
    have hnv : 0 < -(v : ℝ) * Real.sqrt 5 := mul_pos (neg_pos.mpr hv') hs5
    have hsq' : (-(v : ℝ) * Real.sqrt 5) ^ 2 < (u : ℝ) ^ 2 := by
      calc (-(v : ℝ) * Real.sqrt 5) ^ 2
          = (v : ℝ) * (v : ℝ) * (Real.sqrt 5 * Real.sqrt 5) := by ring
        _ = 5 * (v : ℝ) * (v : ℝ) := by rw [hsq5]; ring
        _ < (u : ℝ) ^ 2 := by linarith
    nlinarith
  · simp only [Bool.not_eq_true, intNonneg_false_iff] at hu
    rw [intNonneg_iff] at hv2
    rw [intLt_iff] at h
    have hu' : (u : ℝ) < 0 := by exact_mod_cast hu
    have hv' : (0 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv2
    have hsq : (u : ℝ) * (u : ℝ) < 5 * (v : ℝ) * (v : ℝ) := by exact_mod_cast h
    have hvs : 0 ≤ (v : ℝ) * Real.sqrt 5 := mul_nonneg hv' hs5.le
    have hsq' : (-(u : ℝ)) ^ 2 < ((v : ℝ) * Real.sqrt 5) ^ 2 := by
      calc (-(u : ℝ)) ^ 2 = (u : ℝ) * (u : ℝ) := by ring
        _ < 5 * (v : ℝ) * (v : ℝ) := hsq
        _ = (v : ℝ) * (v : ℝ) * (Real.sqrt 5 * Real.sqrt 5) := by rw [hsq5]; ring
        _ = ((v : ℝ) * Real.sqrt 5) ^ 2 := by ring
    nlinarith

theorem evalZTau_nonneg_of_isNonneg {x : ZTau} (h : x.isNonneg = true) : 0 ≤ evalZTau x := by
  unfold ZTau.isNonneg at h
  simp only [Bool.or_eq_true, ztauEq_iff] at h
  rcases h with rfl | hpos
  · simp
  · exact (evalZTau_pos_of_isPos hpos).le

private theorem int_sq_eq_five_mul_sq : ∀ n : Nat, ∀ u v : Int,
    v.natAbs ≤ n → u * u = 5 * (v * v) → u = 0 ∧ v = 0 := by
  intro n
  induction n with
  | zero =>
    intro u v hv h
    have hv0 : v = 0 := Int.natAbs_eq_zero.mp (Nat.le_zero.mp hv)
    subst hv0
    simp only [mul_zero, mul_self_eq_zero] at h
    exact ⟨h, rfl⟩
  | succ n ih =>
    intro u v hv h
    by_cases hv0 : v = 0
    · subst hv0
      simp only [mul_zero, mul_self_eq_zero] at h
      exact ⟨h, rfl⟩
    · have h5_dvd_sq : ∀ z : Int, (5 : Int) ∣ z * z → (5 : Int) ∣ z := by
        intro z hz
        have hmod : (z * z) % 5 = 0 := Int.emod_eq_zero_of_dvd hz
        rw [Int.mul_emod] at hmod
        have hcases : z % 5 = 0 ∨ z % 5 = 1 ∨ z % 5 = 2 ∨ z % 5 = 3 ∨ z % 5 = 4 := by omega
        rcases hcases with h0 | h0 | h0 | h0 | h0 <;> simp [h0] at hmod
        exact Int.dvd_of_emod_eq_zero h0
      rcases h5_dvd_sq u ⟨v * v, h⟩ with ⟨u', rfl⟩
      have hv2 : v * v = 5 * (u' * u') := by nlinarith
      rcases h5_dvd_sq v ⟨u' * u', hv2⟩ with ⟨v', rfl⟩
      have hu'2 : u' * u' = 5 * (v' * v') := by nlinarith
      have hv'_lt : v'.natAbs ≤ n := by
        have hne : v' ≠ 0 := fun h0 => hv0 (by simp [h0])
        have : (5 * v').natAbs = 5 * v'.natAbs := Int.natAbs_mul 5 v'
        omega
      obtain ⟨rfl, rfl⟩ := ih u' v' hv'_lt hu'2
      exact ⟨by simp, by simp⟩

theorem evalZTau_eq_zero_iff (x : ZTau) : evalZTau x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h2 : 2 * evalZTau x = 0 := by rw [h, mul_zero]
    rw [two_mul_evalZTau] at h2
    set u : Int := 2 * x.a - x.b
    set v : Int := x.b
    have huv : (u : ℝ) = -(v : ℝ) * Real.sqrt 5 := by linarith
    have hsqR : (u : ℝ) * (u : ℝ) = 5 * ((v : ℝ) * (v : ℝ)) := by
      calc (u : ℝ) * (u : ℝ)
          = (-(v : ℝ) * Real.sqrt 5) * (-(v : ℝ) * Real.sqrt 5) := by rw [huv]
        _ = (v : ℝ) * (v : ℝ) * (Real.sqrt 5 * Real.sqrt 5) := by ring
        _ = 5 * ((v : ℝ) * (v : ℝ)) := by rw [Real.mul_self_sqrt (by norm_num)]; ring
    have hsqZ : u * u = 5 * (v * v) := by exact_mod_cast hsqR
    obtain ⟨hu0, hv0⟩ := int_sq_eq_five_mul_sq v.natAbs u v le_rfl hsqZ
    ext
    · change x.a = 0; omega
    · exact hv0
  · rintro rfl; simp

theorem evalZTau_injective : Function.Injective evalZTau := by
  intro x y h
  have : evalZTau (x - y) = 0 := by rw [map_sub, h, sub_self]
  exact sub_eq_zero.mp ((evalZTau_eq_zero_iff _).mp this)

namespace QPoint

@[ext]
theorem ext {u v : QPoint} (hp : u.p = v.p) (hq : u.q = v.q) : u = v := by
  cases u; cases v; simp_all

@[simp] theorem zero_p : (0 : QPoint).p = 0 := rfl
@[simp] theorem zero_q : (0 : QPoint).q = 0 := rfl
@[simp] theorem add_p (u v : QPoint) : (u + v).p = u.p + v.p := rfl
@[simp] theorem add_q (u v : QPoint) : (u + v).q = u.q + v.q := rfl
@[simp] theorem neg_p (u : QPoint) : (-u).p = -u.p := rfl
@[simp] theorem neg_q (u : QPoint) : (-u).q = -u.q := rfl
@[simp] theorem sub_p (u v : QPoint) : (u - v).p = u.p - v.p := rfl
@[simp] theorem sub_q (u v : QPoint) : (u - v).q = u.q - v.q := rfl
@[simp] theorem smul_ztau_p (c : ZTau) (u : QPoint) : (c • u).p = c * u.p := rfl
@[simp] theorem smul_ztau_q (c : ZTau) (u : QPoint) : (c • u).q = c * u.q := rfl
@[simp] theorem smul_int_p (n : Int) (u : QPoint) : (n • u).p = (n : ZTau) * u.p := rfl
@[simp] theorem smul_int_q (n : Int) (u : QPoint) : (n • u).q = (n : ZTau) * u.q := rfl

end QPoint

@[simp] theorem qpointEq_iff (u v : QPoint) : qpointEq u v = true ↔ u = v := by
  simp only [qpointEq, Bool.and_eq_true, ztauEq_iff]
  exact ⟨fun ⟨hp, hq⟩ => QPoint.ext hp hq, fun h => ⟨congr_arg QPoint.p h, congr_arg QPoint.q h⟩⟩

@[simp] theorem qpointEq_false_iff (u v : QPoint) : qpointEq u v = false ↔ u ≠ v := by
  rw [← Bool.not_eq_true, qpointEq_iff]

end Pentagon
