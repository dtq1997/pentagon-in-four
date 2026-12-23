module

public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Nat.Periodic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Basic.Complex.Basic

@[expose] public section

noncomputable section
/-! The first nonzero moment: no spectral decomposition is needed. -/
namespace RegThree
open Function
variable {X : Type*} {a b : Equiv.Perm X} {h : X → ℝ}

/-- A rotation commutes with any other rotation and is inverted by reflections. -/
def Dihedral (a b : Equiv.Perm X) : Prop :=
  (∀ x, a (b x) = b (a x)) ∨ (∀ x, a (b (a x)) = b x)

private theorem doubled (hd : Dihedral a b) (e : ∀ x, h x + h (a x) + h (b x) = 0) :
    ∃ c : Equiv.Perm X, ∀ x, h x + 2 * h (a x) + h (a (a x)) = h (c x) := by
  rcases hd with hc|hc
  · refine ⟨b.trans b,fun x => ?_⟩
    have he := e (b x)
    rw [hc] at he
    change _ = h (b (b x))
    linear_combination e x + e (a x) - he
  · refine ⟨(a.trans b).trans b,fun x => ?_⟩
    have he := e (b (a x))
    rw [hc] at he
    change _ = h (b (b (a x)))
    linear_combination e x + e (a x) - he

/-- Summing one square identity forces a three-cycle on every rotation orbit. -/
theorem three_cycle (hd : Dihedral a b) (hf : HasFiniteSupport h)
    (e : ∀ x, h x + h (a x) + h (b x) = 0) (x : X) :
    h x + h (a x) + h (a (a x)) = 0 := by
  classical
  obtain ⟨c,hc⟩ := doubled hd e
  let p := fun y => h y + h (a y) + h (a (a y))
  let q := fun y => h y ^ 2
  have hq : HasFiniteSupport q := hf.comp (g := fun z => z ^ 2) (by norm_num)
  have hp : HasFiniteSupport p :=
    (hf.fun_add (hf.comp_of_injective a.injective)).fun_add (hf.comp_of_injective (a.trans a).injective)
  have hp' : HasFiniteSupport (fun y => p y ^ 2) := hp.comp (g := fun z => z ^ 2) (by norm_num)
  have ht (f : Equiv.Perm X) : HasFiniteSupport (fun y => q (f y)) := HasFiniteSupport.comp_of_injective (f := q) (g := f) f.injective hq
  have hi (y) : p y ^ 2 + q (b y) + q ((a.trans b) y) + q (a y) = q (c y) + q y + q ((a.trans a) y) := by
    dsimp [p,q]
    rw [← hc y,eq_neg_of_add_eq_zero_right (e y),eq_neg_of_add_eq_zero_right (e (a y))]
    ring
  have hz : ∑ᶠ y, p y ^ 2 = 0 := by
    have e := congrArg (fun f : X → ℝ => ∑ᶠ y, f y) (funext hi)
    rw [finsum_add_distrib (((hp'.fun_add (ht b)).fun_add (ht (a.trans b)))) (ht a),
      finsum_add_distrib (hp'.fun_add (ht b)) (ht (a.trans b)),finsum_add_distrib hp' (ht b),
      finsum_add_distrib ((ht c).fun_add hq) (ht (a.trans a)),finsum_add_distrib (ht c) hq,
      finsum_comp_equiv a,finsum_comp_equiv b,finsum_comp_equiv c,
      finsum_comp_equiv (a.trans b),finsum_comp_equiv (a.trans a)] at e
    exact add_right_cancel ((add_right_cancel (add_right_cancel e)).trans (zero_add _).symm)
  by_contra h
  rw [finsum_eq_sum_of_support_subset _ (fun y hy => hp'.mem_toFinset.mpr hy)] at hz
  exact h (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg (p y))).mp hz x
    (hp'.mem_toFinset.mpr (pow_ne_zero _ h))))

theorem rotation_obstruction {n : ℕ} (hn : ¬ 3 ∣ n) (ha : ∀ x, a^[n] x = x)
    (hd : Dihedral a b) (hf : HasFiniteSupport h) (e : ∀ x, h x + h (a x) + h (b x) = 0)
    (x : X) : h x = 0 := by
  have hp (y : X) : Periodic (fun i : ℕ => h (a^[i] y)) 3 := by
    intro i
    change h (a^[i+3] y) = h (a^[i] y)
    rw [Nat.add_comm,iterate_add_apply]
    let z := a^[i] y
    change h (a (a (a z))) = h z
    linear_combination three_cycle hd hf e (a z) - three_cycle hd hf e z
  have hh (y : X) : h (a^[n%3] y) = h y := (hp y).map_mod_nat n |>.trans (congrArg h (ha y))
  have hh' (y : X) : h (a y) = h y := by
    rcases (show n%3 = 1 ∨ n%3 = 2 by omega) with hm|hm
    · simpa [hm] using hh y
    · have ht : h (a (a (a y))) = h (a y) := by simpa [hm,iterate_succ_apply'] using hh (a y)
      exact ht.symm.trans (hp y 0)
  have ht := three_cycle hd hf e x
  rw [hh' (a x),hh' x] at ht
  linarith
end RegThree

/-! The power moments of any finite point mass. Removing translations by induction. -/
namespace RegThree
open Function Finset

def moment (k : ℕ) (w : ℂ → ℤ) : ℂ := ∑ᶠ z, (w z : ℂ) * z^k

@[simp] theorem moment_zero (k : ℕ) : moment k 0 = 0 := by simp [moment]

variable {u v w : ℂ → ℤ}

private theorem on_support (hw : HasFiniteSupport w) (f : ℂ → ℂ) :
    (∑ᶠ z, (w z : ℂ) * f z) = ∑ z ∈ hw.toFinset, (w z : ℂ) * f z := by
  apply finsum_eq_sum_of_support_subset
  intro z hz
  exact hw.mem_toFinset.mpr (show w z ≠ 0 from fun h => hz (by simp [h]))

private theorem moment_eq_zero (hw : HasFiniteSupport w) (h : ∀ k, moment k w = 0) : w = 0 := by
  classical
  let s := hw.toFinset
  let e := (Fintype.equivFin s).symm
  let f := fun i => (e i).val
  have hf : Injective f := Subtype.val_injective.comp e.injective
  have he : (fun i => (w (f i) : ℂ)) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf
    intro j
    refine (e.sum_comp (fun z : s => (w z.val : ℂ)*z.val^j.val)).trans ?_
    rw [sum_coe_sort s (fun z => (w z : ℂ)*z^j.val)]
    exact (on_support hw (fun z => z^j.val)).symm.trans (h j.val)
  ext z
  by_contra hn
  obtain ⟨i,hi⟩ := e.surjective ⟨z,hw.mem_toFinset.mpr hn⟩
  have ht : (w z : ℂ) = 0 := by simpa [f,hi] using congrFun he i
  exact hn (by exact_mod_cast ht)

private theorem moment_add (hu : HasFiniteSupport u) (hv : HasFiniteSupport v) (k : ℕ) :
    moment k (u + v) = moment k u + moment k v := by
  have hf {g : ℂ → ℤ} (hg : HasFiniteSupport g) : HasFiniteSupport (fun z => (g z : ℂ) * z^k) :=
    (hg.comp (g := fun a : ℤ => (a : ℂ)) (by simp)).mul_left (fun z => z^k)
  simp only [moment,Pi.add_apply,Int.cast_add,add_mul,finsum_add_distrib (hf hu) (hf hv)]

theorem moment_shift (hw : HasFiniteSupport w) {k : ℕ} (h : ∀ j < k, moment j w = 0) (t : ℂ) :
    moment k (fun z => w (z-t)) = moment k w := by
  unfold moment
  rw [← finsum_comp_equiv (Equiv.addRight t)]
  simp only [Equiv.coe_addRight,add_sub_cancel_right]
  rw [on_support hw (fun z => (z+t)^k),on_support hw (fun z => z^k)]
  simp only [add_pow,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_range_succ]
  have hz (j) (hj : j ∈ range k) :
      (∑ z ∈ hw.toFinset, (w z : ℂ) * (z^j * t^(k-j) * (k.choose j : ℂ))) = 0 := by
    simp only [← mul_assoc,← Finset.sum_mul]
    rw [← on_support hw (fun z => z^j),show (∑ᶠ z, (w z : ℂ) * z^j) = 0 from h j (mem_range.mp hj)]
    simp
  rw [Finset.sum_eq_zero hz]
  simp

/-- A relative rotation of period prime to three admits no finite kernel, even if
    the third motion reverses orientation and has an arbitrary translation. -/
theorem no_rotation_kernel {X : Type*} {a b : Equiv.Perm X} {n : ℕ} {W : X → ℂ → ℤ}
    {s t : X → ℂ} (hn : ¬3 ∣ n) (ha : ∀ x, a^[n] x = x) (hd : Dihedral a b)
    (hf : HasFiniteSupport W) (hw : ∀ x, HasFiniteSupport (W x))
    (he : ∀ x z, W x z + W (a x) (z-s x) + W (b x) (z-t x) = 0) : W = 0 := by
  have h (k : ℕ) (x : X) : moment k (W x) = 0 := by
    induction k using Nat.strong_induction_on generalizing x with
    | ind k ih =>
      have hsum (y : X) : moment k (W y) + moment k (W (a y)) + moment k (W (b y)) = 0 := by
        have hf' (u : X) (v : ℂ) : HasFiniteSupport (fun z => W u (z-v)) :=
          (hw _).comp_of_injective (Equiv.subRight v).injective
        rw [← moment_shift (hw (a y)) (fun j hj => ih j hj _) (s y),
          ← moment_shift (hw (b y)) (fun j hj => ih j hj _) (t y),
          ← moment_add (hw _) (hf' _ _),← moment_add ((hw _).add (hf' _ _)) (hf' _ _)]
        exact (congrArg (moment k) (show W y + (fun z => W (a y) (z-s y)) + (fun z => W (b y) (z-t y)) = 0
          from funext (he y))).trans (moment_zero k)
      have hz (f : ℂ →+ ℝ) : f (moment k (W x)) = 0 := by
        apply rotation_obstruction (h := fun y => f (moment k (W y))) hn ha hd _ _ x
        · exact (hf.comp (moment_zero k)).comp (map_zero f)
        · intro y; simp only [← map_add,hsum,map_zero]
      exact Complex.ext (hz Complex.reAddGroupHom) (hz Complex.imAddGroupHom)
  exact funext fun x => moment_eq_zero (hw x) (fun k => h k x)

end RegThree
