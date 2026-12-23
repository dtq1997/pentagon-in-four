module

public import OddFour.Arc

@[expose] public section

/-! `finite.md` lines 69–78. One round on each circle, as a function of the
set D of positive points still demanding a mate. If both ends of the unique
positive-positive edge demand a mate we go forward, omitting its second end.
If only its first end does, go backwards on the whole circle. -/
noncomputable section
open Complex Set
open scoped ComplexConjugate
namespace OddFour
variable {n M : ℕ} {K : ℝ} {z w : ℂ} {D E : Set ℂ}

def eligible (n M : ℕ) (K : ℝ) (z : ℂ) := 0 < z.im ∧ z ∈ body n ∧ outside n M K z

def incident (n M : ℕ) (E : Set ℂ) (z : ℂ) := z ∈ E ∨ back n M z ∈ E

def backwards (n M : ℕ) (D : Set ℂ) (z : ℂ) := ∃ w, circle n M z w ∧ w ∈ D ∧
  0 ≤ (go n M w).im ∧ go n M w ∉ D

def pair (n M : ℕ) (D : Set ℂ) : Set ℂ := {z |
  (backwards n M D z ∧ go n M z ∈ D) ∨
  (¬backwards n M D z ∧ z ∈ D ∧ back n M z ∉ D)}

theorem backwards_transfer (hn : 0 < n) (h : circle n M z w) :
    backwards n M D z ↔ backwards n M D w := by
  constructor <;> rintro ⟨u,hu,he⟩
  · exact ⟨u,(h.symm hn).trans hu,he⟩
  · exact ⟨u,h.trans hu,he⟩

namespace Exterior
variable (X : Exterior n M K) (hD : ∀ ⦃z⦄, z ∈ D → eligible n M K z)
include X

theorem no_fix (hz : outside n M K z) : go n M z ≠ z := by
  intro he
  have hr : rot n ≠ 1 := by
    intro h
    have hh := (rot_parts X.large).2
    rw [h,one_im] at hh
    exact (sin_pos X.large).ne hh
  have h : (rot n - 1) * (z - pivot n M) = 0 := by unfold go at he; linear_combination he
  have hz' := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hr)
  apply hz
  rw [hz',smul_zero]
  exact wedge_mem X.large X.odd (by simp [le_of_lt (cos_pos X.large)]) (by simp)
    (by simp [le_of_lt (sin_pos X.large)])

include hD

theorem reverse_target (hb : backwards n M D z) (hd : go n M z ∈ D) : z.im < 0 := by
  obtain ⟨w,hw,hdw,hp,hn⟩ := hb
  by_contra! hz
  have h := X.unique (hD hdw).2.2 (hw.symm X.npos) ⟨(hD hdw).1.le,hp⟩ ⟨hz,(hD hd).1.le⟩
  exact hn (h.symm ▸ hd)

omit X hD in
theorem forward_target (hb : ¬backwards n M D z) (hd : z ∈ D) :
    go n M z ∈ D ∨ (go n M z).im < 0 := by
  by_contra! he
  exact hb ⟨z,.refl _,hd,he.2,he.1⟩

theorem no_three (hd : z ∈ D) (hb : back n M z ∈ D) : back n M (back n M z) ∉ D := by
  intro he
  have h := X.unique (hD he).2.2 (X.circle_go (back n M (back n M z)))
  simp only [doublePositive,go_back] at h
  have h' := h ⟨(hD he).1.le,(hD hb).1.le⟩ ⟨(hD hb).1.le,(hD hd).1.le⟩
  exact X.no_fix (hD he).2.2 ((go_back _).trans h'.symm)

theorem pair_disjoint (hz : z ∈ pair n M D) : back n M z ∉ pair n M D := by
  have h := backwards_transfer (D := D) X.npos (X.circle_back z)
  simp only [pair,mem_ofPred_eq,go_back,← h] at hz ⊢
  rintro (⟨hb,hd⟩|⟨hb,hd,_⟩)
  · exact (not_lt.mpr (hD hd).1.le) (X.reverse_target hD hb ((hz.resolve_right (fun he => he.1 hb)).2))
  · exact (hz.resolve_left (fun he => hb he.1)).2.2 hd

theorem pair_covers (hd : z ∈ D) : incident n M (pair n M D) z := by
  have h := backwards_transfer (D := D) X.npos (X.circle_back z)
  simp only [incident,pair,mem_ofPred_eq,go_back,← h]
  by_cases hb : backwards n M D z
  · exact .inr (.inl ⟨hb,hd⟩)
  by_cases he : back n M z ∈ D
  · exact .inr (.inr ⟨hb,he,X.no_three hD hd he⟩)
  exact .inl (.inr ⟨hb,hd,he⟩)

theorem pair_hits (h : incident n M (pair n M D) z) : z ∈ D ∨ z.im < 0 ∧ z ∈ body n := by
  rcases h with (⟨hb,hd⟩|⟨_,hd,_⟩)|(⟨_,hd⟩|⟨hb,hd,_⟩)
  · have hn := X.reverse_target hD hb hd
    have h' := X.negative_back (hD hd).2.1 (by rwa [back_go])
    exact .inr ⟨hn,by rwa [back_go] at h'⟩
  · exact .inl hd
  · exact .inl (by rwa [go_back] at hd)
  · have h' := forward_target hb hd
    rw [go_back] at h'
    refine h'.imp_right fun hn => ⟨hn,?_⟩
    simpa only [go_back] using X.negative_go (hD hd).2.1 (hD hd).1 (by rwa [go_back])

end Exterior
end OddFour
