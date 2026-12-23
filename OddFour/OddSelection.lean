module

public import OddFour.FoldPairs

@[expose] public section

/-! `finite.md` lines 137–148. Outside the central region the outer matching
is unchanged. Inside it the mod-two identity and the four-index bound leave
only counts 1 and 3. -/
noncomputable section
open Complex Filter Pentagon Set
open scoped ComplexConjugate Classical
namespace OddFour
variable {n M : ℕ} {B : ℝ} {E F : Set ℂ}

def degree (n M : ℕ) (E : Set ℂ) (z : ℂ) := preimageCount n M (planar E) (complexToPlane z)

@[simp] theorem degree_star (n M : ℕ) (E : Set ℂ) (z : ℂ) : degree n M E (conj z) = degree n M E z :=
  count_star _ _ _ _

@[simp] theorem scale_star (M : ℕ) (z : ℂ) : scaleNorm M (conj z) = scaleNorm M z := by simp [scaleNorm]

@[simp] theorem hit_star (n : ℕ) (z : ℂ) : hit (body n) (conj z) = hit (body n) z := by
  by_cases h : z ∈ body n
  · simp [hit,h,conj_mem_body.mpr h]
  simp [hit,h,mt conj_mem_body.mp h]

theorem degree_le (n M : ℕ) (E : Set ℂ) (z : ℂ) : degree n M E z ≤ 4 :=
  by
    unfold degree preimageCount
    exact (Finset.card_filter_le _ _).trans (by simp)

theorem degree_toggle (n M : ℕ) (E F : Set ℂ) (z : ℂ) :
    (degree n M (toggle E F) z : ZMod 2) = (degree n M E z : ZMod 2) + degree n M F z := by
  simp only [degree,count_mod,ends_toggle,Pi.add_apply]
  exact add_add_add_comm _ _ _ _

theorem Parameters.go_bound (P : Parameters n M) (z : ℂ) : scaleNorm M (go n M z) ≤ 1 + scaleNorm M z := by
  simpa only [act_turn] using (scale_act (M := M) (turn n M) z).trans
    (add_le_add_left (Short.goStep P).bound _)

theorem Parameters.far_count (P : Parameters n M) (hs : ∀ z ∈ F, scaleNorm M z ≤ B)
    {z : ℂ} (hz : B+1 < scaleNorm M z) : degree n M (toggle E F) z = degree n M E z := by
  have hh (w : ℂ) (hw : B+1 < scaleNorm M w) : w ∉ F ∧ back n M w ∉ F := by
    have h := P.go_bound (back n M w)
    rw [go_back] at h
    exact ⟨fun e => by linarith [hs _ e],fun e => by linarith [hs _ e]⟩
  obtain ⟨h₁,h₂⟩ := hh z hz
  obtain ⟨h₃,h₄⟩ := hh (conj z) (by simpa only [scale_star])
  have he (w : ℂ) (h : w ∉ F) : hit (toggle E F) w = hit E w := by
    by_cases hw : w ∈ E
    · have e : w ∈ toggle E F := fun t => h (t.mp hw)
      simp [hit,e,hw]
    have e : w ∉ toggle E F := fun t => t (iff_of_false hw h)
    simp [hit,e,hw]
  simp only [degree,count_planar,he _ h₁,he _ h₂,he _ h₃,he _ h₄]

theorem Parameters.chain (P : Parameters n M) (hM : n ∣ M) (hB : 13 ≤ B)
    (hr : Rule (· ∈ E)) (hc : ∀ z : ℂ, 0 < z.im →
      degree n M E z + hit (outerDefect n M E) z = hit (body n) z ∧
      (z ∈ outerDefect n M E → scaleNorm M z ≤ B)) : BoundaryMod n M (chainBound n B) (ink (outerDefect n M E)) := by
  obtain ⟨ι,hi,⟨D⟩⟩ := P.folder hB
  have hh := P.paired_defect hM hr (F := outerDefect n M E) (fun _ h => h.1) (fun z hz => (hc z hz).1)
  have h := D.fold_paired P hB hh
  rwa [D.fold_fixed (F := outerDefect n M E) (fun z hz => ⟨hz.2.1,(hc z hz.1).2 hz⟩)] at h

/-- The pointwise invariant preserved by all subsequent reduction steps. -/
def Good (n M : ℕ) (Q : ℝ) (E : Set ℂ) (z : ℂ) := degree n M E z = hit (body n) z ∨
  degree n M E z = 3 ∧ z ∈ body n ∧ scaleNorm M z ≤ Q

theorem good_star {z : ℂ} : Good n M B E (conj z) ↔ Good n M B E z := by
  simp only [Good,degree_star,scale_star,hit_star,conj_mem_body]

theorem odd_selection (hn : 5 ≤ n) (ho : Odd n) : ∃ Q : ℝ, 0 < Q ∧
    ∀ (M : ℕ), 0 < M → n ∣ M → (∀ z, scaleNorm M z ≤ Q → z ∈ body n) →
      ∃ E : Set ℂ, Rule (· ∈ E) ∧ ∀ᶠ z in clean n M, Good n M Q E z := by
  obtain ⟨b,hb,h⟩ := outer_matching hn ho
  let B := b+13
  have hB : 13 ≤ B := by unfold B; linarith
  let Q := chainBound n B+1
  have hQ : b ≤ Q := by unfold Q chainBound pathBound B; linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨Q,hb.trans_le hQ,?_⟩
  intro M hm hM hq
  let P : Parameters n M := ⟨hn,ho,hm⟩
  obtain ⟨E,hr,_,hc⟩ := h M hm
  obtain ⟨F,hs,hf,he⟩ := P.chain hM hB hr (fun z hz => ⟨(hc z hz).1,
    fun e => ((hc z hz).2 e).trans (by unfold B; linarith)⟩)
  refine ⟨_,hr.toggle hs,?_⟩
  have hu : ∀ᶠ z in clean n M, 0 < z.im → Good n M Q (toggle E F) z := by
    filter_upwards [he] with z he hz
    obtain ⟨ht,hd⟩ := hc z hz
    change degree n M E z + _ = _ at ht
    rcases le_or_gt (scaleNorm M z) Q with hl|hl
    · have hx := hq z hl
      have hy : conj z ∉ outerDefect n M E := fun e => by have := e.1; rw [conj_im] at this; linarith
      have he' : (degree n M F z : ZMod 2) = ink (outerDefect n M E) z := by
        rw [degree,count_mod]; change sym _ _ = _
        rw [he,sym,show ink (outerDefect n M E) (conj z) = 0 by simp [ink,hy],add_zero]
      have ha : (degree n M (toggle E F) z : ZMod 2) = 1 := by
        rw [degree_toggle,he',← ink_cast,← Nat.cast_add,ht,hit,ite_eq_left hx,Nat.cast_one]
      have hk := congrArg ZMod.val ha
      rw [ZMod.val_natCast,ZMod.val_one] at hk
      have hd' := degree_le n M (toggle E F) z
      unfold Good
      rw [show hit (body n) z = 1 by simp [hit,hx]]
      exact or_iff_not_imp_left.mpr fun e => ⟨by omega,hx,hl⟩
    · left
      have hne : z ∉ outerDefect n M E := fun e => hl.not_ge ((hd e).trans hQ)
      rw [P.far_count hf hl]
      simpa only [hit,hne,↓reduceIte,add_zero] using ht
  filter_upwards [clean_im,hu,clean_conj.eventually hu] with z hz h₁ h₂
  exact hz.lt_or_gt.elim (fun e => good_star.mp (h₂ (by simpa))) h₁
end OddFour
