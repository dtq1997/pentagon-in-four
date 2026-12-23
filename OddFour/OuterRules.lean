module

public import OddFour.Fan
public import OddFour.Rules

@[expose] public section

/-! `finite.md` lines 75–82: neither radius comparisons nor infinitely many
branches are needed for the final selection. -/
noncomputable section
open Complex Set Pentagon
open scoped ComplexConjugate
namespace OddFour
variable {n M : ℕ} {K : ℝ} {D : Set ℂ}

theorem flat_go (n M : ℕ) : Flat (go n M) :=
  (.const _ : Flat (fun _ => pivot n M)).add ((Flat.id.sub (.const _)).mul _)

theorem flat_back (n M : ℕ) : Flat (back n M) :=
  (.const _ : Flat (fun _ => pivot n M)).add ((Flat.id.sub (.const _)).mul _)

theorem Rule.incident (h : Rule (· ∈ D)) : Rule (OddFour.incident n M D) :=
  h.either (h.comp (flat_back n M))

namespace Parameters
variable (P : Parameters n M)
include P

theorem body_rule : Rule (· ∈ body n) := by
  have h (i : Fin n) := Rule.le (Form.const (-Real.cos (alpha n))) (Flat.id.mul (rot n ^ i.val)).1
  exact (Rule.every h).congr fun _ => P.half_planes.symm

theorem eligible_rule : Rule (eligible n M K) := by
  have h := P.body_rule.comp ((Flat.id.sub (.const (pivot n M))).smul ((M : ℝ)/K))
  exact (Rule.lt Form.im).both (P.body_rule.both h.neg)

theorem backwards_rule (h : Rule (· ∈ D)) : Rule (backwards n M D) := by
  let f (i : Fin n) (z : ℂ) := pivot n M + rot n ^ i.val * (z - pivot n M)
  have hf (i : Fin n) : Flat (f i) := (Flat.const _).add ((Flat.id.sub (.const _)).mul _)
  have hr := h.both ((Rule.le (.const 0) (flat_go n M).2).both (h.comp (flat_go n M)).neg)
  apply (Rule.some_index (fun i => hr.comp (hf i))).congr
  intro z
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨f i z,P.circle_iff.mpr ⟨i,rfl⟩,hi⟩
  · rintro ⟨w,hw,hd⟩
    obtain ⟨i,rfl⟩ := P.circle_iff.mp hw
    exact ⟨i,hd⟩

theorem pair_rule (h : Rule (· ∈ D)) : Rule (· ∈ pair n M D) := by
  have hr := P.backwards_rule h
  exact (hr.both (h.comp (flat_go n M))).either (hr.neg.both (h.both (h.comp (flat_back n M)).neg))

theorem pending_rule (k : ℕ) : Rule (· ∈ pending n M K k) := by
  induction k with
  | zero => exact Rule.const False
  | succ k ih =>
    have h : Rule (incident n M (pair n M (pending n M K k))) := (P.pair_rule ih).incident
    exact P.eligible_rule.both (h.comp Flat.star).neg
end Parameters

theorem outer_matching (hn : 5 ≤ n) (ho : Odd n) : ∃ B : ℝ, 0 < B ∧ ∀ M : ℕ, 0 < M →
    ∃ E : Set ℂ, Rule (· ∈ E) ∧ Rule (· ∈ outerDefect n M E) ∧ ∀ z : ℂ, 0 < z.im →
      preimageCount n M (planar E) (complexToPlane z) + hit (outerDefect n M E) z = hit (body n) z ∧
      (z ∈ outerDefect n M E → ‖z‖ * M ≤ B) := by
  obtain ⟨K,hk,h⟩ := exterior_cut hn ho
  refine ⟨K+1,by positivity,?_⟩
  intro M hm
  have X := h M hm
  obtain ⟨k,he⟩ := X.stable
  have hr := X.pair_rule (X.pending_rule (K := K) k)
  have hi := hr.incident (n := n) (M := M)
  exact ⟨_,hr,(Rule.lt Form.im).both (X.body_rule.both (hi.neg.both (hi.comp Flat.star).neg)),
    X.outer_count k he⟩
end OddFour
