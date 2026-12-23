module

public import OddFour.Recursion

@[expose] public section

/-! `finite.md` lines 69–82. A stable iterate gives a partial matching in the
outer polygon. Its four-source count is at most one, and any missed upper
point is at scaled distance at most K+1 from the origin. -/
noncomputable section
open Complex Set Pentagon
open scoped ComplexConjugate Classical
namespace OddFour
variable {n M : ℕ} {K : ℝ} {D E : Set ℂ} {z : ℂ}

def planar (E : Set ℂ) : Set Plane := complexToPlane.symm ⁻¹' E

def hit (E : Set ℂ) (z : ℂ) : ℕ := if z ∈ E then 1 else 0

theorem turn_back (n M : ℕ) (z : ℂ) : (turn n M)⁻¹ (complexToPlane z) = complexToPlane (back n M z) := by
  apply (turn n M).injective
  rw [IsometryEquiv.apply_inv_self,turn_complex]
  exact congrArg complexToPlane (go_back (n:=n) (M:=M) z).symm

@[simp] theorem planar_iff {E : Set ℂ} {z : ℂ} : complexToPlane z ∈ planar E ↔ z ∈ E := by
  simp [planar]

theorem count_planar (n M : ℕ) (E : Set ℂ) (z : ℂ) :
    preimageCount n M (planar E) (complexToPlane z) =
    (hit E z + hit E (back n M z)) + (hit E (conj z) + hit E (back n M (conj z))) := by
  rw [preimageCount,Finset.card_eq_sum_ones,Finset.sum_filter]
  simp only [Fin.sum_univ_succ,preimages,Matrix.cons_val_zero,Matrix.cons_val_succ,
    reflect_complex,turn_back,planar_iff,Finset.univ_eq_empty,Finset.sum_empty,add_zero,hit,add_assoc]

def outerDefect (n M : ℕ) (E : Set ℂ) := {z | 0 < z.im ∧ z ∈ body n ∧
  ¬incident n M E z ∧ ¬incident n M E (conj z)}

theorem pair_count (h : ∀ ⦃z⦄, z ∈ E → back n M z ∉ E) (z : ℂ) :
    hit E z + hit E (back n M z) = if incident n M E z then 1 else 0 := by
  by_cases hz : z ∈ E
  · simp [hit,hz,h hz,incident]
  · simp [hit,hz,incident]

theorem demand_subset (n M : ℕ) (K : ℝ) (k : ℕ) :
    ∀ ⦃z⦄, z ∈ pending n M K k → eligible n M K z := fun _ h => pending_eligible h

namespace Exterior
variable (X : Exterior n M K)
include X

theorem outer_decision (k : ℕ) (hk : pending n M K k = pending n M K (k+1))
    (hz : 0 < z.im) : incident n M (pair n M (pending n M K k)) z ↔
      eligible n M K z ∧ ¬incident n M (pair n M (pending n M K k)) (conj z) := by
  change _ ↔ z ∈ pending n M K (k+1)
  rw [← hk]
  exact ⟨fun h => (X.pair_hits (demand_subset n M K k) h).resolve_right (fun h' => hz.not_ge h'.1.le),
    X.pair_covers (demand_subset n M K k)⟩

theorem outer_count (k : ℕ) (hk : pending n M K k = pending n M K (k+1)) :
    let E := pair n M (pending n M K k)
    ∀ z : ℂ, 0 < z.im →
      preimageCount n M (planar E) (complexToPlane z) + hit (outerDefect n M E) z = hit (body n) z ∧
      (z ∈ outerDefect n M E → ‖z‖ * M ≤ K + 1) := by
  intro E z hz
  have hd : incident n M E z ↔ eligible n M K z ∧ ¬incident n M E (conj z) :=
    X.outer_decision k hk hz
  have hm : incident n M E (conj z) → z ∈ body n := by
    intro h
    rcases X.pair_hits (demand_subset n M K k) h with h|h
    · have h' := pending_eligible h
      rw [eligible,conj_im] at h'; linarith [h'.1]
    · exact conj_mem_body.mp h.2
  constructor
  · have hh : ∀ ⦃w⦄, w ∈ E → back n M w ∉ E := fun _ h => X.pair_disjoint (demand_subset n M K k) h
    rw [count_planar,pair_count hh,pair_count hh]
    simp only [hit,outerDefect,mem_ofPred_eq,hz,true_and]
    by_cases hx : incident n M E (conj z)
    · simp [hd,hx,hm hx]
    by_cases hy : incident n M E z
    · simp [hx,hy,(hd.mp hy).1.2.1]
    simp [hx,hy]
  · rintro ⟨_,hm,hn,hc⟩
    exact X.inner_bound X.positive (fun ho => hn (hd.mpr ⟨⟨hz,hm,ho⟩,hc⟩))

end Exterior
end OddFour
