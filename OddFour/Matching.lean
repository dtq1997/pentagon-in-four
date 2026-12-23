module

public import OddFour.Simultaneous

@[expose] public section

/-! Process each colour once. Choose a multiple of n only after fixing both
uniform bounds (the location of the exceptional centres and the radius). -/
noncomputable section
open Complex Set Filter
open scoped Classical
namespace OddFour
variable {n M R : ℕ} {E : Set ℂ} {Q : ℝ}

theorem Parameters.sweep (P : Parameters n M) (hr : P.Reducible R)
    (hb : ∀ z, scaleNorm M z ≤ R + Q → z ∈ body n)
    (he : Rule (· ∈ E)) (hg : ∀ᶠ z in clean n M, Good n M Q E z)
    (s : Finset (ℂ → Prop)) (hs : ∀ p ∈ s, Rule p ∧ P.Apart R p) :
    ∃ F : Set ℂ, Rule (· ∈ F) ∧ ∀ᶠ z in clean n M, Good n M Q F z ∧
      (degree n M F z = 3 → ∀ p ∈ s, ¬p z) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨E,he,by simpa⟩
  | @insert p s _ ih =>
    obtain ⟨F,hf,h⟩ := ih (fun _ hi => hs _ (Finset.mem_insert_of_mem hi))
    obtain ⟨hp,ha⟩ := hs p (Finset.mem_insert_self _ _)
    refine ⟨_,P.paint_rule R hp hf,?_⟩
    filter_upwards [h,P.simultaneous ha hr hb (h.mono fun _ hx => hx.1)] with z hz hw
    refine ⟨hw.1,fun e q hq => ?_⟩
    rcases Finset.mem_insert.mp hq with rfl|hm
    · exact (hw.2 e).2
    exact hz.2 (hw.2 e).1 q hm

theorem matching (hn : 5 ≤ n) (ho : Odd n) : ∃ (M : ℕ), 0 < M ∧ n ∣ M ∧
    ∃ E : Set ℂ, Rule (· ∈ E) ∧ ∀ᶠ z in clean n M, degree n M E z = hit (body n) z := by
  obtain ⟨R,hR⟩ := uniform_table ho
  obtain ⟨Q,hQ,h⟩ := odd_selection hn ho
  obtain ⟨b,hb,hi⟩ := inner_size hn ho
  obtain ⟨k,hk⟩ := exists_nat_gt ((R+Q)/b)
  have hk' : 0 < k := by exact_mod_cast (show (0 : ℝ) < k from lt_trans (by positivity) hk)
  let M := n*k
  have hm : 0 < M := Nat.mul_pos (by omega) hk'
  have hM : n ∣ M := dvd_mul_right _ _
  let P : Parameters n M := ⟨hn,ho,hm⟩
  have hsize : (R:ℝ)+Q ≤ b*M := by
    apply ((div_lt_iff₀ hb).mp hk).le.trans
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_mul_of_pos_left k (by omega : 0 < n))) hb.le
  have hin (z : ℂ) (hz : scaleNorm M z ≤ R+Q) : z ∈ body n :=
    hi _ (le_of_mul_le_mul_right (hz.trans hsize) (by exact_mod_cast hm : (0:ℝ) < M))
  obtain ⟨E,he,hg⟩ := h M hm hM (fun z hz => hin _ (hz.trans (le_add_of_nonneg_left (Nat.cast_nonneg R))))
  obtain ⟨s,hc,hs⟩ := P.palette R
  obtain ⟨F,hf,hh⟩ := P.sweep (hR M P) hin he hg s hs
  refine ⟨M,hm,hM,F,hf,?_⟩
  filter_upwards [hh] with z hz
  obtain ⟨p,hp,hz'⟩ := hc z
  exact hz.1.resolve_right fun e => hz.2 e.1 p hp hz'
end OddFour
