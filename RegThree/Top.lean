module

public import Mathlib.Algebra.Order.Group.Basic
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Tactic.Abel
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.Group.Unbundled.Basic

@[expose] public section

/-! A cyclic three-term transport equation, viewed at the greatest support point. -/
namespace RegThree
open Function
variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
  {n : ℕ} {x m : ℕ → G}

omit [AddCommGroup G] [IsOrderedAddMonoid G] in
/-- A monotone periodic sequence has no strict steps. -/
theorem no_rise (hn : 0 < n) (hp : Periodic x n) (h : ∀ i, x i ≤ x (i+1))
    (i : ℕ) : x i = x (i+1) :=
  (h i).antisymm <| (monotone_nat_of_le_succ h (show i+1 ≤ i+n by omega)).trans_eq (hp i)

/-- If two adjacent maxima are distinct, the third term has to balance the larger one. -/
def TopRule (x m : ℕ → G) : Prop :=
  ∀ i, x i ≠ x (i+1) → x (i+2) + m i = max (x i) (x (i+1))

theorem TopRule.tie {c : ℕ → G} (h : TopRule x m) (hn : 0 < n)
    (hx : Periodic x n) (hc : Periodic c n) (hm : ∀ i, m i = c (i+1) - c i) :
    ∃ i, x i = x (i+1) := by
  by_contra! hne
  let y := fun i => x (i+1) + c i
  have hy : Periodic y n := by
    intro i
    simp only [y, show i+n+1 = i+1+n by omega, hx (i+1), hc i]
  have he (i : ℕ) : y (i+1) = max (x i) (x (i+1)) + c i := by
    rw [← h i (hne i), hm i, add_assoc, sub_add_cancel]
  have hy' (i : ℕ) : y i ≤ y (i+1) := by
    rw [he]; exact add_le_add_left (le_max_right ..) _
  have hle (i : ℕ) : x i ≤ x (i+1) := by
    have ht := no_rise hn hy hy' i
    rw [he] at ht
    exact (le_max_left ..).trans_eq (add_right_cancel ht.symm)
  exact hne 0 (no_rise hn hx hle 0)

omit [AddCommGroup G] [IsOrderedAddMonoid G] in
/-- The shortest interval from a strict rise to a tie has only strict falls inside. -/
theorem rise_tie (hn : 0 < n) (hx : Periodic x n) (hr : ∃ i, x i < x (i+1))
    (ht : ∃ i, x i = x (i+1)) :
    ∃ i l : ℕ, 0 < l ∧ x i < x (i+1) ∧ x (i+l) = x (i+l+1) ∧
      ∀ j, 0 < j → j < l → x (i+j+1) < x (i+j) := by
  classical
  let P := fun l => ∃ i, x i < x (i+1) ∧ x (i+l) = x (i+l+1)
  have hp : ∃ l, P l := by
    obtain ⟨i,hi⟩ := hr
    obtain ⟨j,hj⟩ := ht
    have hp' : Periodic x (i*n) := by simpa using hx.nat_mul i
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le
      (show i ≤ j+i*n from (Nat.le_mul_of_pos_right i hn).trans (Nat.le_add_left ..))
    refine ⟨l,i,hi,?_⟩
    rw [← hl, show j+i*n+1 = j+1+i*n by omega, hp' j, hp' (j+1), hj]
  let l := Nat.find hp
  obtain ⟨i,hi,he⟩ : P l := Nat.find_spec hp
  have hmin {a} (ha : a < l) : ¬ P a := Nat.find_min hp ha
  refine ⟨i,l,Nat.pos_of_ne_zero (fun h0 => hi.ne (by simpa [h0] using he)),hi,he,?_⟩
  intro j hj hjl
  rcases lt_trichotomy (x (i+j)) (x (i+j+1)) with h|h|h
  · exact False.elim (hmin (a := l-j) (by omega) ⟨i+j,h,by rwa [show i+j+(l-j) = i+l by omega]⟩)
  · exact False.elim (hmin hjl ⟨i,hi,h⟩)
  · exact h

/-- On a descending run each shift is a sum of two drops, with zero end drops. -/
theorem TopRule.run (h : TopRule x m) (hn : 0 < n) (hx : Periodic x n)
    (hr : ∃ i, x i < x (i+1)) (ht : ∃ i, x i = x (i+1)) :
    ∃ (i l : ℕ) (b : ℕ → G), 0 < l ∧ b 0 = 0 ∧ b l = 0 ∧
      (∀ j, j ≤ l → 0 ≤ b j) ∧
      ∀ j, j < l → m (i+j) = b j + b (j+1) := by
  obtain ⟨i,l,hl,hi,he,hd⟩ := rise_tie hn hx hr ht
  let b := fun j => if j = 0 then 0 else x (i+j) - x (i+j+1)
  refine ⟨i,l,b,hl,ite_eq_left rfl,by simp [b,hl.ne',he],?_,?_⟩
  · intro j hj
    rcases eq_or_lt_of_le hj with rfl|hj
    · simp [b,he]
    by_cases h0 : j = 0
    · simp [h0,b]
    simpa [b,h0] using sub_nonneg.mpr (hd j (Nat.pos_of_ne_zero h0) hj).le
  · intro j hj
    simp only [b, Nat.add_assoc, Nat.succ_ne_zero, ↓reduceIte]
    by_cases hj0 : j = 0
    · subst j
      have ht' := h i hi.ne
      rw [max_eq_right hi.le] at ht'
      simpa using (eq_sub_of_add_eq' ht')
    · have hd' := hd j (Nat.pos_of_ne_zero hj0) hj
      have ht' := h (i+j) hd'.ne'
      rw [max_eq_left hd'.le] at ht'
      rw [ite_eq_right hj0, ← Nat.add_assoc, ← Nat.add_assoc, sub_add_sub_cancel]
      exact eq_sub_of_add_eq' ht'

omit [IsOrderedAddMonoid G] [LinearOrder G] in
/-- A geometrically rotating shift written as `p j + p (j+1)`.
The difference between this and the drop sequence merely changes sign. -/
theorem run_ends {b p : ℕ → G} {l : ℕ} (h0 : b 0 = 0) (hl : b l = 0)
    (h : ∀ j, j < l → p j + p (j+1) = b j + b (j+1)) :
    p l = p 0 ∨ p l = -p 0 := by
  have he (j : ℕ) (hj : j ≤ l) : p j - b j = p 0 ∨ p j - b j = -p 0 := by
    induction j with
    | zero => exact .inl (by rw [h0,sub_zero])
    | succ j ih =>
      have hop : p (j+1) - b (j+1) = -(p j - b j) := by
        rw [eq_neg_iff_add_eq_zero, sub_add_sub_comm, add_comm (p _), add_comm (b _), h j hj, sub_self]
      rw [hop]
      exact (ih (Nat.le_of_succ_le hj)).symm.imp (fun e => by rw [e,neg_neg]) (congrArg Neg.neg)
  simpa only [hl,sub_zero] using he l le_rfl

end RegThree

/-! Passing to the greatest support points. A common lower bound represents empty slices. -/
namespace RegThree
open Function Finset
variable {G : Type*} [AddCommGroup G] {w : ℕ → G → ℤ} {m : ℕ → G} {n : ℕ}

structure Transport (w : ℕ → G → ℤ) (m : ℕ → G) (n : ℕ) : Prop where
  period : Periodic w n
  bounded : ∃ s : Finset G, ∀ i z, w i z ≠ 0 → z ∈ s
  live : ∃ i z, w i z ≠ 0
  step : ∀ i z, w i z + w (i+1) z + w (i+2) (z - m i) = 0

variable [LinearOrder G] [IsOrderedAddMonoid G]

theorem Transport.tops (hw : Transport w m n) (hn : 0 < n) (hm : 0 < m 0) :
    ∃ x, Periodic x n ∧ TopRule x m ∧ ∃ i, x i < x (i+1) := by
  classical
  obtain ⟨s,hs⟩ := hw.bounded
  obtain ⟨i₀,z₀,h₀⟩ := hw.live
  let d := s.min' ⟨z₀,hs i₀ z₀ h₀⟩ - m 0
  have bot (i z) (h : w i z ≠ 0) : d < z :=
    (sub_lt_self _ hm).trans_le (min'_le _ _ (hs i z h))
  let top := fun f : G → ℤ => (insert d (s.filter fun z => f z ≠ 0)).max' (insert_nonempty ..)
  let x := top ∘ w
  have hx : Periodic x n := hw.period.comp top
  have low (i) : d ≤ x i := le_max' _ _ (mem_insert_self ..)
  have up (i z) (h : w i z ≠ 0) : z ≤ x i :=
    le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ⟨hs _ _ h,h⟩))
  have hit (i) (h : d < x i) : w i (x i) ≠ 0 := by
    have ha : x i ∈ insert d (s.filter fun z => w i z ≠ 0) := max'_mem _ _
    exact (mem_filter.mp ((mem_insert.mp ha).resolve_left h.ne')).2
  have bound (i) (h : d < x (i+2)) : x (i+2) + m i ≤ max (x i) (x (i+1)) := by
    have he := hw.step i (x (i+2) + m i)
    rw [add_sub_cancel_right] at he
    by_contra! hc
    have ha := mt (up i _) (not_le_of_gt ((le_max_left ..).trans_lt hc))
    have hb := mt (up (i+1) _) (not_le_of_gt ((le_max_right ..).trans_lt hc))
    exact hit _ h (by simpa [not_not.mp ha,not_not.mp hb] using he)
  refine ⟨x,hx,?_,?_⟩
  · intro i hi
    let y := max (x i) (x (i+1))
    have he : w (i+2) (y - m i) ≠ 0 := by
      intro hz
      have hz' := hw.step i y
      rw [hz,add_zero] at hz'
      rcases hi.lt_or_gt with h|h
      · have ha := not_not.mp (mt (up i (x (i+1))) (not_le_of_gt h))
        exact hit _ ((low i).trans_lt h) (by simpa [y,max_eq_right h.le,ha] using hz')
      · have ha := not_not.mp (mt (up (i+1) (x i)) (not_le_of_gt h))
        exact hit _ ((low (i+1)).trans_lt h) (by simpa [y,max_eq_left h.le,ha] using hz')
    have hy := up _ _ he
    exact (bound i ((bot _ _ he).trans_le hy)).antisymm (sub_le_iff_le_add.mp hy)
  · by_contra! h
    have hc (i) : x i = x (i+1) := (antitone_nat_of_succ_le h (show i+1 ≤ i+n by omega)
      |>.trans' (hx i).symm.le).antisymm (h i)
    have hc' (i) : x i = x 0 := by
      induction i with
      | zero => rfl
      | succ i ih => exact (hc i).symm.trans ih
    have h2 : d < x (0+2) := by
      rw [hc',← hc' i₀]; exact (bot _ _ h₀).trans_le (up _ _ h₀)
    have hb := bound 0 h2
    rw [hc' (0+2),hc' (0+1),max_self] at hb
    exact (lt_add_of_pos_right _ hm).not_ge hb

end RegThree
