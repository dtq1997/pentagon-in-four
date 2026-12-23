module

public import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.Ring

/-! Finite ball counts on an odd cycle. All bounds, including the choice of
the radius, use natural numbers only. -/

namespace OddFour

/-- Weight the edge count by `m+1` and the cycle count by `1`. -/
public theorem growth_of_two_counts {m x y u v : ℕ} (hs : u + v = x + 2)
    (he : 2*u + 3*v ≤ 2*y) (hc : (m+1)*u ≤ m*y) :
    (3*m+3)*(x+2) ≤ (3*m+2)*y := by
  rw [← hs]
  calc
    _ = (m+1)*(2*u + 3*v) + (m+1)*u := by ring
    _ ≤ (m+1)*(2*y) + m*y := Nat.add_le_add (Nat.mul_le_mul_left _ he) hc
    _ = _ := by ring

/-- Sample only the chosen chain of radii. The first step
supplies the factor `2` even when `N 0 = 0`. -/
public theorem finite_growth_lower_bound {m j : ℕ} {N : ℕ → ℕ} (hj : 0 < j)
    (h : ∀ i < j, (3*m+3)*(N i + 2) ≤ (3*m+2)*N (i+1)) :
    2*(3*m+3)^j ≤ (3*m+2)^j * N j := by
  induction j with
  | zero => exact (Nat.lt_irrefl _ hj).elim
  | succ i ih =>
    have prev : 2*(3*m+3)^i ≤ (3*m+2)^i * (N i + 2) := by
      cases i with
      | zero => simp
      | succ i =>
        exact (ih (Nat.succ_pos _) fun k hk => h k (Nat.lt_succ_of_lt hk)).trans
          (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
    calc
      _ = (3*m+3) * (2*(3*m+3)^i) := by rw [pow_succ', Nat.mul_left_comm]
      _ ≤ (3*m+3) * ((3*m+2)^i * (N i + 2)) := Nat.mul_le_mul_left _ prev
      _ = (3*m+2)^i * ((3*m+3) * (N i + 2)) := Nat.mul_left_comm _ _ _
      _ ≤ (3*m+2)^i * ((3*m+2) * N (i+1)) := Nat.mul_le_mul_left _ (h i (Nat.lt_succ_self _))
      _ = _ := by rw [Nat.pow_succ, Nat.mul_assoc]

/- A block of `a*s` steps gains a factor of at least `s`. -/
private theorem block_growth {a : ℕ} (ha : 0 < a) (s : ℕ) :
    a^(a*s) * s ≤ (a+1)^(a*s) := by
  have bound (k : ℕ) : a^k * k ≤ a * (a+1)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        _ = a * (a^k * k + a^k) := by rw [pow_succ',Nat.mul_assoc,Nat.mul_succ]
        _ ≤ a * (a * (a+1)^k + (a+1)^k) := Nat.mul_le_mul_left _
          (Nat.add_le_add ih (Nat.pow_le_pow_left (Nat.le_succ a) k))
        _ = _ := by rw [pow_succ',Nat.succ_mul]
  apply Nat.le_of_mul_le_mul_left _ ha
  rw [Nat.mul_left_comm]
  exact bound (a*s)

/-- Choose the radius `j*l+1` via its step count `j`.
Take `n+1` blocks of `a*s` steps. The polynomial costs at most
`n*d^n * s^n`, whereas the blocks gain at least `s^(n+1)`. -/
public theorem exists_forbidden_radius (m n l : ℕ) :
    ∃ j : ℕ, 0 < j ∧ (3*m+2)^j * (n*(2*(j*l)+1)^n) < 2*(3*m+3)^j := by
  let a := 3*m+2
  let d := 2*(a*(n+1)*l)+1
  let s := n*d^n+1
  let j := a*s*(n+1)
  have ha : 0 < a := Nat.succ_pos _
  have hs : 0 < s := Nat.succ_pos _
  refine ⟨j, Nat.mul_pos (Nat.mul_pos ha hs) (Nat.succ_pos _), ?_⟩
  have hbox : 2*(j*l)+1 ≤ d*s := calc
    _ ≤ 2*(j*l)+s := Nat.add_le_add_left hs _
    _ = _ := by unfold j d; rw [Nat.succ_mul (2*(a*(n+1)*l)) s]; ac_rfl
  have hpoly : n*(2*(j*l)+1)^n < s^(n+1) := calc
    _ ≤ n*(d*s)^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbox n)
    _ = n*d^n * s^n := by rw [Nat.mul_pow, Nat.mul_assoc]
    _ < s * s^n := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.pow_pos hs)
    _ = _ := (pow_succ' _ _).symm
  calc
    _ < a^j * s^(n+1) := Nat.mul_lt_mul_of_pos_left hpoly (Nat.pow_pos ha)
    _ ≤ (a+1)^j := by
      unfold j
      rw [Nat.pow_mul a (a*s), Nat.pow_mul (a+1) (a*s), ← Nat.mul_pow]
      exact Nat.pow_le_pow_left (block_growth ha s) _
    _ ≤ 2*(3*m+3)^j := Nat.le_mul_of_pos_left _ (by decide : 0 < 2)

end OddFour
