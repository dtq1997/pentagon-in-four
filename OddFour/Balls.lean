module

public import OddFour.Counts
public import OddFour.FiniteGrowth
public import Mathlib.Combinatorics.SimpleGraph.Metric

@[expose] public section

/-! Closed graph balls. Extended distance keeps other connected components out. -/
open SimpleGraph Set
namespace OddFour.Copies
variable {V : Type*} {X E : SimpleGraph V} {x y z : V} {t u : ℕ}

def disk (X : SimpleGraph V) (x : V) (t : ℕ) := {y | X.edist y x ≤ t}

@[simp] theorem center_mem : x ∈ disk X x t := by simp [disk]

@[simp] theorem disk_zero (X : SimpleGraph V) (x : V) : disk X x 0 = {x} := by
  ext
  simp [disk]

theorem enlarge (h : t ≤ u) : disk X x t ⊆ disk X x u :=
  fun y hy => le_trans (show X.edist y x ≤ t from hy) (Nat.cast_le.mpr h)

theorem around (hy : y ∈ disk X x t) (hz : z ∈ disk X y u) : z ∈ disk X x (t+u) := by
  apply le_trans (SimpleGraph.edist_triangle (v := y))
  rw [Nat.cast_add,add_comm (t : ℕ∞)]
  exact add_le_add hz hy

theorem step (hy : y ∈ disk X x t) (ha : X.Adj y z) : z ∈ disk X x (t+1) :=
  around hy (show z ∈ disk X y 1 by simp [disk,edist_eq_one_iff_adj.mpr ha.symm])

theorem back (hy : y ∈ disk X x (t+1)) : y = x ∨ ∃ z ∈ disk X x t, X.Adj z y := by
  change X.edist y x ≤ ((t+1 : ℕ) : ℕ∞) at hy
  obtain ⟨w,hw⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hy)
  have hn : w.length ≤ t+1 := Nat.cast_le.mp (hw.trans_le hy)
  cases w with
  | nil => exact Or.inl rfl
  | cons h w =>
    refine Or.inr ⟨_,le_trans w.edist_le (Nat.cast_le.mpr ?_),h.symm⟩
    exact Nat.le_of_succ_le_succ hn

theorem disk_spreads (X : SimpleGraph V) (x : V) (t : ℕ) : Spreads X (disk X x t) := by
  intro P hp
  have iff_center (u : ℕ) (hu : u ≤ t) (y : V) (hy : y ∈ disk X x u) : P y ↔ P x := by
    induction u generalizing y with
    | zero => simp only [disk_zero,mem_singleton_iff] at hy; rw [hy]
    | succ u ih =>
      rcases back hy with rfl | ⟨z,hz,hzy⟩
      · rfl
      have hz' := enlarge (Nat.le_of_succ_le hu) hz
      have hy' := enlarge hu hy
      exact Iff.trans ⟨hp _ hy' _ hz' hzy.symm,hp _ hz' _ hy' hzy⟩ (ih (Nat.le_of_succ_le hu) _ hz)
  exact fun y hy h z hz => (iff_center _ le_rfl _ hz).mpr ((iff_center _ le_rfl _ hy).mp h)

/-- Only the `j` cuts along a single chain of balls and the volume at
its last radius are needed. The steps need not be equal. No matching or dissection data. -/
structure Bounds (X : SimpleGraph V) (x : V) (m j : ℕ) (r : ℕ → ℕ) : Prop where
  room : ∀ i < j, r i + 2 ≤ r (i+1)
  steps : 0 < j
  four : ∀ v, (X.neighborSet v).ncard = 4
  gain : Gain X m
  six : ∀ i < j, Six X (disk X x (r i + 1)) (disk X x (r (i+1)))
  finite : (disk X x (r j+1)).Finite
  gap : (3*m+2)^j * (disk X x (r j)).ncard < 2*(3*m+3)^j

variable {m j : ℕ} {r : ℕ → ℕ}

/-- Isolated vertices on the outer sphere do not matter. -/
theorem Bounds.reduce_internal (H : Bounds X x m j r)
    (hE : E ≤ X) (hs : E.support ⊆ disk X x (r j+1)) (hx : (E.neighborSet x).ncard = 3)
    (hpos : ∀ y ∈ disk X x (r j), 0 < (E.neighborSet y).ncard) :
    ∃ F : SimpleGraph V, F ≤ X ∧ F.support ⊆ E.support ∧ (F.neighborSet x).ncard = 1 ∧
      ∀ y, ∃ k : ℕ, (E.neighborSet y).ncard = (F.neighborSet y).ncard + 2*k := by
  classical
  let _ := finite_darts H.finite hs
  rcases reduce_or_barrier hE hx with h | ⟨A,hA,hax,⟨B⟩⟩
  · exact h
  let N (i : ℕ) := (disk X x (r i) ∩ B.vacant).ncard
  have fin := H.finite.subset (enlarge (Nat.le_succ (r j)))
  have hv : N j ≤ (disk X x (r j)).ncard := ncard_le_ncard inter_subset_left fin
  apply False.elim (H.gap.not_ge (le_trans (finite_growth_lower_bound H.steps (N := N) ?_)
    (Nat.mul_le_mul_left _ hv)))
  intro i hi
  have mono : MonotoneOn r (Iic j) := monotoneOn_of_le_succ ordConnected_Iic
    fun k _ _ hk => (Nat.le_add_right _ _).trans (H.room k hk)
  have below {k : ℕ} (hk : k ≤ j) : r k ≤ r j :=
    mono (mem_Iic.mpr hk) (mem_Iic.mpr le_rfl) hk
  have hp (y : V) (hy : y ∈ disk X x (r i)) : ∃ d : E.Dart, d.fst = y ∧ d ∉ A := by
    have hh := remaining hA hax y
    have hpos' := hpos y (enlarge (below hi.le) hy)
    have hne : {d : ↑(Aᶜ) | d.val.fst = y}.ncard ≠ 0 := by
      intro hzero
      rw [hzero,zero_add] at hh
      split at hh
      · subst y; exact (by decide : (3 : ℕ) ≠ 2) (hx.symm.trans hh)
      · exact hpos'.ne' hh
    obtain ⟨d,hd⟩ := Set.nonempty_of_ncard_ne_zero hne
    exact ⟨d.val,hd,d.prop⟩
  obtain ⟨f,hf⟩ := B.select hax center_mem hp
  have hc : Nat.card (↥(disk X x (r i) ∩ B.vacant) ⊕ ↥A) = N i + 2 := by
    let _ : Finite ↥(disk X x (r i) ∩ B.vacant) :=
      ((fin.subset (enlarge (below hi.le))).inter_of_left B.vacant).to_subtype
    rw [Nat.card_sum,Nat.card_coe_set_eq A,hA]
    rfl
  let _ : Finite (↥(disk X x (r i) ∩ B.vacant) ⊕ ↥A) := Finite.of_injective f f.injective
  have hcount := B.two_counts f (by rw [hc]; exact Nat.le_add_left _ _) (fun i => step (hf i) (hE (f i).val.adj))
    (fin.subset (enlarge (below hi))) (fun _ hy _ he => enlarge (H.room i hi) (step hy he))
    H.four (disk_spreads X x _) (H.six i hi) H.gain
  rw [hc] at hcount
  obtain ⟨u,v,hu,he,hv⟩ := hcount
  exact growth_of_two_counts hu he hv

end OddFour.Copies
