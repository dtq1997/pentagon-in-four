module

public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section
/-! Integer point masses in the additive group of the plane. No choice of lattice. -/
namespace RegThree
open AddMonoidAlgebra

abbrev Mass := AddMonoidAlgebra ℤ ℂ

scoped instance : UniqueSums ℂ := by
  let f : ℂ →ₙ+ ℝ ×ₗ ℝ := ⟨fun z => toLex (z.re,z.im), fun _ _ => rfl⟩
  apply UniqueSums.of_injective_addHom f _ inferInstance
  intro x y h
  exact Complex.ext (congrArg (fun z => (ofLex z).1) h) (congrArg (fun z => (ofLex z).2) h)

def X (v : ℂ) : Mass := single v 1

def weight : Mass →+* ℤ := liftNCRingHom (RingHom.id ℤ) 1 (fun _ _ => Commute.all ..)

@[simp] theorem weight_X (v : ℂ) : weight (X v) = 1 := by
  simp [weight, X, liftNCRingHom_single]

@[simp] theorem X_zero : X 0 = 1 := one_def.symm

theorem X_mul (v w : ℂ) : X v * X w = X (v+w) := by simp [X,single_mul_single]

theorem X_unit (v : ℂ) : IsUnit (X v) :=
  ⟨⟨X v, X (-v),by simp [X_mul],by simp [X_mul]⟩, rfl⟩

theorem X_injective : Function.Injective X := fun _ _ h =>
  Finsupp.single_left_injective one_ne_zero (congrArg (fun a : Mass => a.coeff) h)

@[simp] theorem shift_coeff (v : ℂ) (f : Mass) (z : ℂ) : (X v * f).coeff z = f.coeff (z-v) := by
  rw [X,coeff_single_mul_apply,one_mul,sub_eq_neg_add]

def diff (v : ℂ) := X v - 1

theorem diff_ne {v : ℂ} (h : v ≠ 0) : diff v ≠ 0 :=
  sub_ne_zero.mpr (fun he => h (X_injective (he.trans X_zero.symm)))

theorem diff_coeff (v : ℂ) (f : Mass) (z : ℂ) :
    (diff v * f).coeff z = f.coeff (z-v) - f.coeff z := by
  rw [diff,sub_mul,one_mul,coeff_sub,sub_apply,shift_coeff]

/-- Cancellation of a factor modulo a principal ideal, not comaximality. -/
def Cancels (p q : Mass) : Prop := ∀ f, p ∣ q*f → p ∣ f

variable {p q s : Mass}

theorem Cancels.mul (hq : Cancels p q) (hs : Cancels p s) : Cancels p (q*s) := by
  intro f h; rw [mul_assoc] at h; exact hs _ (hq _ h)

theorem cancels_unit (p : Mass) (hu : IsUnit q) : Cancels p q :=
  fun _ h => hu.dvd_mul_left.mp h

/-- Push the second copy of `f` past its full projected width. Cutting the resulting
    primitive by the same half-plane commutes with the first difference. -/
theorem cancels_diff {d e : ℂ} (φ : ℂ →+ ℝ) (hd : φ d = 0) (he : φ e = 1) :
    Cancels (diff d) (diff e) := by
  classical
  intro f hf
  obtain ⟨b,hb⟩ := (f.coeff.support.finite_toSet.image (fun z => |φ z|)).bddAbove
  have bound (z) (hz : f.coeff z ≠ 0) : -b ≤ φ z ∧ φ z ≤ b :=
    abs_le.mp (hb ⟨z,Finsupp.mem_support_iff.mpr hz,rfl⟩)
  obtain ⟨n,hn⟩ := exists_nat_gt (b+b)
  have hpow : diff e ∣ diff (n • e) := by
    simpa only [diff,X,single_pow,one_pow] using sub_dvd_pow_sub_pow (X e) 1 n
  have hh : diff d ∣ f - X (n • e)*f := by
    rw [← neg_sub,← sub_one_mul]
    exact dvd_neg.mpr (hf.trans (mul_dvd_mul_right hpow f))
  obtain ⟨g,hg⟩ := hh
  refine ⟨ofCoeff (g.coeff.filter (fun z => φ z ≤ b)),?_⟩
  apply AddMonoidAlgebra.ext
  ext z
  rw [diff_coeff,coeff_ofCoeff,Finsupp.filter_apply,Finsupp.filter_apply,map_sub,hd,sub_zero]
  split_ifs with hz
  · have hz' : f.coeff (z-n • e) = 0 := by
      by_contra hne
      have h := (bound _ hne).1
      rw [map_sub,map_nsmul,he,nsmul_eq_mul,mul_one] at h
      linarith
    have h := congrArg (fun a : Mass => a.coeff z) hg
    simpa only [coeff_sub,sub_apply,shift_coeff,hz',sub_zero,diff_coeff] using h
  · rw [sub_self]; exact not_not.mp (fun hne => hz (bound z hne).2)
end RegThree

/-! The integrality obstruction uses only the sum of coefficients, not an area formula. -/
namespace RegThree
open Function
variable {I Y : Type*} {D : I → Mass} {p q : Mass}

/-- `p` cancels from fractions whose multiples by each `D i` are integral. -/
def Clears (D : I → Mass) (p : Mass) : Prop := ∀ f, (∀ i, p ∣ D i * f) → p ∣ f

theorem clears_of_unit (D : I → Mass) (hp : IsUnit p) : Clears D p := fun _ _ => hp.dvd

theorem Cancels.clears {i : I} (h : Cancels p (D i)) : Clears D p := fun f hf => h f (hf i)

theorem Clears.mul (hp : Clears D p) (hq : Clears D q) : Clears D (p*q) := by
  intro f hf
  obtain ⟨g,rfl⟩ := hp f (fun i => (dvd_mul_right p q).trans (hf i))
  by_cases h : p = 0
  · simp [h]
  have he (i) := hf i
  simp only [mul_left_comm (D _) p,mul_dvd_mul_iff_left h] at he ⊢
  exact hq _ he

/-- Three translated copies, indexed by arbitrary frames. -/
structure Kernel (a b : Equiv.Perm Y) (s t : Y → ℂ) (W : Y → Mass) : Prop where
  finite : HasFiniteSupport W
  live : W ≠ 0
  step : ∀ y, W y + X (s y)*W (a y) + X (t y)*W (b y) = 0

variable {a b : Equiv.Perm Y} {s t : Y → ℂ}

private theorem total_dvd {Z C : Y → Mass} (hf : HasFiniteSupport Z)
    (he : ∀ y, Z y + X (s y)*Z (a y) + X (t y)*Z (b y) = C y) :
    3 ∣ ∑ᶠ y, weight (C y) := by
  let g := weight ∘ Z
  have hg : HasFiniteSupport g := hf.comp (map_zero weight)
  have e (y) : weight (C y) = g y + g (a y) + g (b y) := by simp [← he y,g]
  have ha : HasFiniteSupport (fun y => g (a y)) := HasFiniteSupport.comp_of_injective (f := g) (g := a) a.injective hg
  have hb : HasFiniteSupport (fun y => g (b y)) := HasFiniteSupport.comp_of_injective (f := g) (g := b) b.injective hg
  simp_rw [e]
  rw [finsum_add_distrib (hg.fun_add ha) hb,
      finsum_add_distrib hg ha,finsum_comp_equiv a,finsum_comp_equiv b]
  exact ⟨∑ᶠ y, g y,by ring⟩

theorem kernel_of_minors {N : I → Y → Mass} {C : Y → Mass} {i : I}
    (hd : D i ≠ 0) (hc : Clears D (D i)) (hC : ¬ 3 ∣ ∑ᶠ y, weight (C y))
    (hf : ∀ j, HasFiniteSupport (N j))
    (he : ∀ j y, N j y + X (s y)*N j (a y) + X (t y)*N j (b y) = D j * C y) :
    ∃ W, Kernel a b s t W := by
  let W := fun j y => D i * N j y - D j * N i y
  by_cases hl : ∃ j, W j ≠ 0
  · obtain ⟨j,hj⟩ := hl
    refine ⟨W j, ((hf j).fun_mul_right (fun _ => D i)).fun_sub
      ((hf i).fun_mul_right (fun _ => D j)),hj,fun y => ?_⟩
    dsimp [W]
    linear_combination D i * he j y - D j * he i y
  push Not at hl
  have hdiv (y) := hc (N i y) fun j =>
    (show D i ∣ D j * N i y from ⟨N j y, (sub_eq_zero.mp (congrFun (hl j) y)).symm⟩)
  choose Z hZ using hdiv
  have hfZ : HasFiniteSupport Z := by
    apply HasFiniteSupport.of_comp (f := fun z => D i*z) _ (mul_zero _) (mul_right_injective₀ hd)
    rw [show (fun z => D i*z) ∘ Z = N i from (funext hZ).symm]
    exact hf i
  apply False.elim ∘ hC
  apply total_dvd (a := a) (b := b) (s := s) (t := t) hfZ
  intro y
  apply mul_left_cancel₀ hd
  rw [← he i y,hZ y,hZ (a y),hZ (b y)]; ring
end RegThree
