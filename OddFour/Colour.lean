module

public import OddFour.Rules
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.SuccPred.Archimedean
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! `finite.md` lines 232–239. Three colours per motion, regardless of its
period or displacement. Compare consecutive points in lexicographic order,
treating the exterior as a single top element. In a constant run of comparison
bits, mark alternate positions, starting at the penultimate position. -/
noncomputable section
open Complex Set Function
open scoped Classical
namespace OddFour
variable {f : ℂ → ℂ}

/-- Finite lookahead: the recurrence is exact once a change of bit is in view. -/
private theorem alternate (hg : Flat f) {b : ℂ → Prop} (hb : Rule b) (k : ℕ) :
    ∃ q, Rule q ∧ ∀ z, (¬ ∀ i ≤ k, b (f^[i] z) ↔ b z) →
      (q z ↔ (b z ↔ b (f z)) ∧ ¬q (f z)) := by
  have he : Rule (fun z => b z ↔ b (f z)) := hb.iff (hb.comp hg)
  induction k with
  | zero => exact ⟨_,.const False,fun z h => (h (by simp)).elim⟩
  | succ k ih =>
    obtain ⟨q,hq,h⟩ := ih
    refine ⟨_,he.both (hq.comp hg).neg,fun z hz => and_congr_right fun e => ?_⟩
    apply not_congr (h _ ?_)
    intro hc
    apply hz
    rintro (_|i) hi
    · simp
    rw [iterate_succ_apply]
    exact (hc i (Nat.le_of_succ_le_succ hi)).trans e.symm

/-- Give all exterior points the same key, greater than every interior key. -/
private def rank (T : Set ℂ) (z : ℂ) : WithTop (Lex (ℝ × ℝ)) :=
  if z ∈ T then ↑(toLex (z.re,z.im)) else ⊤

private theorem rank_rule {T : Set ℂ} (ht : Rule (· ∈ T)) (hf : Flat f) :
    Rule fun z => rank T z < rank T (f z) := by
  have he := (Rule.le hf.1 .re).both (Rule.le .re hf.1)
  have hs := (Rule.le .re hf.1).neg.either (he.both (Rule.le hf.2 .im))
  apply (ht.both ((ht.comp hf).both hs).neg).congr
  intro z
  by_cases hz : z ∈ T <;> by_cases hw : f z ∈ T <;>
    simp [rank,hz,hw,← not_le (a := (toLex ((f z).re,(f z).im))),Prod.Lex.le_iff,le_antisymm_iff]

/-- No isometry, convexity, or regularity of the frame is used here.
Same-colour adjacent points must be fixed, even if the second one is not
assumed to be in the frame. -/
theorem three_colours_of_return {T : Set ℂ} (ht : Rule (· ∈ T)) (hf : Flat f)
    {k : ℕ} (hk : 0 < k) (hret : ∀ z ∈ T, f^[k] z ∈ T → f^[k] z = z) :
    ∃ p : Fin 3 → ℂ → Prop, (∀ i, Rule (p i)) ∧ (∀ z, ∃ i, p i z) ∧
      ∀ i z, z ∈ T → p i z → p i (f z) → f z = z := by
  let b (z : ℂ) := rank T z < rank T (f z)
  have hb : Rule b := rank_rule ht hf
  obtain ⟨q,hq,h⟩ := alternate hf hb k
  let p : Fin 3 → ℂ → Prop := ![q,fun z => ¬q z ∧ b z,fun z => ¬q z ∧ ¬b z]
  refine ⟨p,?_,?_,?_⟩
  · intro i; fin_cases i
    · exact hq
    · exact hq.neg.both hb
    · exact hq.neg.both hb.neg
  · intro z
    by_cases e : q z
    · exact ⟨0,e⟩
    exact (em (b z)).elim (fun a => ⟨1,e,a⟩) (fun a => ⟨2,e,a⟩)
  intro i z hz hi hj
  have hc : ∀ j ≤ k, b (f^[j] z) ↔ b z := by
    by_contra e
    have hs := h z e
    fin_cases i
    · exact (hs.mp hi).2 hj
    · exact hi.1 (hs.mpr ⟨iff_of_true hi.2 hj.2,hj.1⟩)
    · exact hi.1 (hs.mpr ⟨iff_of_false hi.2 hj.2,hj.1⟩)
  let r (j : ℕ) := rank T (f^[j] z)
  have hstep (j) (hj : j ≤ k) : r j < r (j+1) ↔ b z := by
    rw [← hc j hj]; simp only [r,b,iterate_succ_apply']
  have hmem (i) (hi : r i < ⊤) : f^[i] z ∈ T := by
    by_contra hn; simp [r,rank,hn] at hi
  have hloop (hi : r k < ⊤) : r k = r 0 := congrArg (rank T) (hret _ hz (hmem _ hi))
  by_cases e : b z
  · have up : StrictMonoOn r (Iic k) := strictMonoOn_of_lt_succ ordConnected_Iic
      fun j _ hj _ => (hstep _ hj).mpr e
    exact ((up (mem_Iic.mpr hk.le) (mem_Iic.mpr le_rfl) hk).ne'
      (hloop (((hstep _ le_rfl).mpr e).trans_le le_top))).elim
  have down : AntitoneOn r (Iic k) := antitoneOn_of_succ_le ordConnected_Iic
    fun j _ hj _ => le_of_not_gt fun a => e ((hstep _ hj).mp a)
  have h₁ := down (mem_Iic.mpr hk.le) (mem_Iic.mpr hk) (Nat.zero_le 1)
  have h₂ := down (mem_Iic.mpr hk) (mem_Iic.mpr le_rfl) hk
  have h₃ : r 1 < ⊤ := h₁.trans_lt (by simp [r,rank,hz])
  rw [hloop (h₂.trans_lt h₃)] at h₂
  have hm : f z ∈ T := hmem _ h₃
  simpa [r,rank,hz,hm,← Complex.ext_iff] using h₁.antisymm h₂

end OddFour
