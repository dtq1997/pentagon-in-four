module

public import OddFour.Pairing

@[expose] public section

/-! `finite.md` lines 69–82. Iterate the decision for a pending positive
point. A change after k+1 iterations requires a change on the reflected
circle after k. Two such dependencies cost at least 2d² in squared radius. -/
noncomputable section
open Complex Set
open scoped ComplexConjugate
namespace OddFour
variable {n M : ℕ} {K : ℝ} {z w : ℂ} {D E : Set ℂ}

def pending (n M : ℕ) (K : ℝ) : ℕ → Set ℂ
  | 0 => ∅
  | k+1 => {z | eligible n M K z ∧ ¬incident n M (pair n M (pending n M K k)) (conj z)}

theorem pending_eligible {k : ℕ} (hz : z ∈ pending n M K k) : eligible n M K z := by
  cases k with
  | zero => exact (notMem_empty z hz).elim
  | succ k => exact hz.1

def changed (n M : ℕ) (K : ℝ) (k : ℕ) (z : ℂ) :=
  ¬(z ∈ pending n M K k ↔ z ∈ pending n M K (k+1))

theorem changed.eligible {k : ℕ} (h : changed n M K k z) : OddFour.eligible n M K z := by
  by_contra hn
  exact h (iff_of_false (mt pending_eligible hn) (mt pending_eligible hn))

namespace Parameters
variable (P : Parameters n M)
include P

theorem incident_congr (h : ∀ w, circle n M z w → (w ∈ D ↔ w ∈ E)) :
    incident n M (pair n M D) z ↔ incident n M (pair n M E) z := by
  have hb (w : ℂ) (hw : circle n M z w) : backwards n M D w ↔ backwards n M E w := by
    unfold backwards
    apply exists_congr
    intro v
    apply and_congr_right
    intro hv
    rw [h v (hw.trans hv),h _ ((hw.trans hv).trans (P.circle_go v))]
  have hp (w : ℂ) (hw : circle n M z w) : w ∈ pair n M D ↔ w ∈ pair n M E := by
    simp only [pair,mem_ofPred_eq,hb _ hw,h _ hw,h _ (hw.trans (P.circle_go w)),
      h _ (hw.trans (P.circle_back w))]
  exact or_congr (hp _ (.refl _)) (hp _ (P.circle_back _))

theorem next_change {k : ℕ} (h : changed n M K (k+1) z) :
    ∃ w, circle n M (conj z) w ∧ changed n M K k w := by
  by_contra! he
  apply h
  exact and_congr_right fun _ => not_congr (P.incident_congr (fun w hw => not_not.mp (he w hw)))

theorem mirror_radius (z : ℂ) : radius n M (conj z) ^ 2 =
    radius n M z ^ 2 + 2 * height n M * z.im := by
  simp only [radius,Complex.sq_norm,normSq_apply,sub_re,sub_im,conj_re,conj_im,pivot_im P.large]
  ring
end Parameters

namespace Exterior
variable (X : Exterior n M K)
include X

theorem two_step {k : ℕ} (h : changed n M K (k+2) z) :
    ∃ u, changed n M K k u ∧ radius n M z^2 + 2 * height n M ^ 2 ≤ radius n M u^2 := by
  obtain ⟨w,hw,h₁⟩ := X.next_change h
  obtain ⟨u,hu,h₂⟩ := X.next_change h₁
  have hz := h.eligible.1
  have hp := h₁.eligible.1
  have hd := height_pos X.large X.pos
  have hs : height n M ≤ z.im + w.im := by
    by_contra! he
    have heq := X.strip h₁.eligible.2.2 (hw.symm X.npos)
      (by rw [abs_of_pos hp]; linarith) (by rw [conj_im,abs_neg,abs_of_pos hz]; linarith)
    have hi := congrArg im heq
    rw [conj_im] at hi
    linarith
  refine ⟨u,h₂,?_⟩
  rw [hu.norm_eq X.npos,X.mirror_radius,hw.norm_eq X.npos,X.mirror_radius]
  nlinarith

theorem changes_bound (k : ℕ) (z : ℂ) (h : changed n M K (2*k) z) :
    radius n M z ^ 2 + k * (2 * height n M ^ 2) ≤ (1 + ‖pivot n M‖)^2 := by
  induction k generalizing z with
  | zero =>
    rw [Nat.cast_zero,zero_mul,add_zero]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add_left (body_size h.eligible.2.1) _)) _
  | succ k ih =>
    rw [Nat.mul_succ] at h
    obtain ⟨u,hu,h₁⟩ := X.two_step h
    rw [Nat.cast_succ]
    linarith [ih u hu]

theorem stable : ∃ k : ℕ, pending n M K k = pending n M K (k+1) := by
  have hd := height_pos X.large X.pos
  obtain ⟨k,hk⟩ := exists_nat_gt ((1 + ‖pivot n M‖)^2 / (2 * height n M^2))
  rw [div_lt_iff₀ (by positivity)] at hk
  refine ⟨2*k,Set.ext fun z => ?_⟩
  by_contra he
  linarith [X.changes_bound k z he,sq_nonneg (radius n M z)]

end Exterior
end OddFour
