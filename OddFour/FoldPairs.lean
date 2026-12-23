module

public import OddFour.ChainMod

@[expose] public section

/-! The common fold is linear on endpoint multiplicities. Split each pair
according to the two cells, and use one bounded word per nonempty patch. -/
noncomputable section
open Complex Filter Set Pentagon Finset
open scoped Classical
namespace OddFour
variable {n M : ℕ} {B : ℝ} {ι : Type} [Fintype ι] {p : ℂ → Prop} {g : Rigid}

def chainBound (n : ℕ) (B : ℝ) := pathBound n (4*B) + 2*B

theorem Parameters.compact_pair (P : Parameters n M) (hb : 13 ≤ B) (hr : Rule p)
    (hg : g ∈ motionGroup n M) (h : ∀ z, p z → scaleNorm M z ≤ 2*B ∧ scaleNorm M (act g z) ≤ 2*B) :
    BoundaryMod n M (chainBound n B) (fun z => bit (p z) + bit (p (act g⁻¹ z))) := by
  by_cases hp : ∃ z, p z
  · obtain ⟨z,hz⟩ := hp
    have hd := dist_triangle (act g 0) (act g z) 0
    rw [act_dist,dist_zero_left,dist_zero_right,dist_zero_right] at hd
    have hc : reach M g ≤ 4*B := by
      have hl := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) M)
      rw [add_mul] at hl
      have hu := h z hz
      unfold reach scaleNorm at *
      linarith only [hl,hu.1,hu.2]
    apply ((P.bounded_route (by linarith) hg hc).boundary hr (fun z hz => (h z hz).1)).congr
    exact Eventually.of_forall fun z => by simp [push]
  · apply BoundaryMod.zero.congr
    exact Eventually.of_forall fun z => by simp [not_exists.mp hp]

namespace Folder
variable (D : Folder n M B ι)

def fold (u : ℂ → ZMod 2) (z : ℂ) := ∑ i, if D.cell i (act (D.step i) z) then u (act (D.step i) z) else 0

theorem fold_add (u v : ℂ → ZMod 2) : D.fold (u+v) = D.fold u + D.fold v := by
  funext z
  simp only [fold,Pi.add_apply,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split <;> simp

theorem fold_congr {u v : ℂ → ZMod 2} (he : u =ᶠ[clean n M] v) : D.fold u =ᶠ[clean n M] D.fold v := by
  have h : ∀ᶠ z in clean n M, ∀ i, u (act (D.step i) z) = v (act (D.step i) z) :=
    eventually_all.mpr fun i => (act_clean (D.mem i)).eventually he
  filter_upwards [h] with z hz
  simp only [fold,hz]

theorem split_bit (z : ℂ) (q : Prop) (h : q → z ∈ body n) :
    (∑ i, bit (q ∧ D.cell i z)) = bit q := by
  by_cases hq : q
  · obtain ⟨i,hi,hu⟩ := D.cover z (h hq)
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · simp [hi]
    intro j _ hji
    simp [show ¬D.cell j z from fun hj => hji (hu j hj)]
  simp [hq]

theorem fold_fixed {F : Set ℂ} (h : ∀ z ∈ F, z ∈ body n ∧ scaleNorm M z ≤ B) : D.fold (ink F) = ink F := by
  funext z
  rw [fold,ink,← D.split_bit z (z ∈ F) (fun e => (h z e).1)]
  refine sum_congr rfl fun i _ => ?_
  have he : (act (D.step i) z ∈ F ∧ D.cell i (act (D.step i) z)) ↔ (z ∈ F ∧ D.cell i z) := by
    constructor
    · rintro ⟨hf,hc⟩
      have hh := D.fix i _ hc (h _ hf).2
      rw [act_inv] at hh
      rw [hh]; exact ⟨hf,hc⟩
    · rintro ⟨hf,hc⟩
      have hh := congrArg (act (D.step i)) (D.fix i _ hc (h _ hf).2)
      rw [act_inv'] at hh
      rw [← hh]; exact ⟨hf,hc⟩
  rw [← he]
  split <;> simp [*,ink]

def patch (p : ℂ → Prop) (g : Rigid) (i j : ι) (z : ℂ) :=
  p z ∧ D.cell i z ∧ D.cell j (act g⁻¹ z)

theorem fold_pair_eq (hb : ∀ z, p z → z ∈ body n ∧ act g⁻¹ z ∈ body n) :
    D.fold (fun z => bit (p z) + bit (p (act g z))) =
      ∑ i, ∑ j, fun z => bit (D.patch p g i j (act (D.step i) z)) +
        bit (D.patch p g i j (act g (act (D.step j) z))) := by
  funext z
  simp only [Finset.sum_apply (M := fun _ : ℂ => ZMod 2),sum_add_distrib]
  rw [sum_comm (f := fun i j => bit (D.patch p g i j (act g (act (D.step j) z))))]
  rw [← sum_add_distrib,fold]
  refine sum_congr rfl fun i _ => ?_
  generalize act (D.step i) z = w
  have h₁ := D.split_bit (act g⁻¹ w) (p w ∧ D.cell i w) (fun h => (hb w h.1).2)
  have h₂ := D.split_bit (act g w) (p (act g w) ∧ D.cell i w) (fun h => (hb _ h.1).1)
  simp only [patch,act_inv]
  rw [show (∑ j, bit (p w ∧ D.cell i w ∧ D.cell j (act g⁻¹ w))) = bit (p w ∧ D.cell i w)
        by simpa only [and_assoc] using h₁,
      show (∑ j, bit (p (act g w) ∧ D.cell j (act g w) ∧ D.cell i w)) = bit (p (act g w) ∧ D.cell i w)
        by simpa only [and_assoc,and_comm,and_left_comm] using h₂]
  split <;> simp [*]

theorem fold_pair (P : Parameters n M) (hB : 13 ≤ B) (hp : Rule p) (hg : g ∈ motionGroup n M)
    (hb : ∀ z, p z → z ∈ body n ∧ act g⁻¹ z ∈ body n) :
    BoundaryMod n M (chainBound n B) (D.fold (fun z => bit (p z) + bit (p (act g z)))) := by
  rw [D.fold_pair_eq hb]
  apply BoundaryMod.sum; intro i; apply BoundaryMod.sum; intro j
  have hi := D.mem i
  have hj := (motionGroup n M).inv_mem (D.mem j)
  have hk := (motionGroup n M).inv_mem hg
  have hr := (hp.both ((D.rule i).both ((D.rule j).comp (act_flat hk)))).comp (act_flat hi)
  have h : Rule (fun z => D.patch p g i j (act (D.step i) z)) := hr
  have hm := (motionGroup n M).mul_mem hj (Subgroup.mul_mem _ hk hi)
  have he (z : ℂ) : act (D.step i) (act ((D.step j)⁻¹ * (g⁻¹ * D.step i))⁻¹ z) =
      act g (act (D.step j) z) := by simp only [mul_inv_rev,inv_inv,act_mul,act_inv']
  simp only [← he]
  apply P.compact_pair hB h hm
  intro z hz
  have h₁ := D.bound i _ hz.2.1
  rw [act_inv] at h₁
  rw [act_mul,act_mul]
  exact ⟨h₁,D.bound j _ hz.2.2⟩

theorem fold_paired (P : Parameters n M) (hB : 13 ≤ B) {u : ℂ → ZMod 2} (hu : Paired n M u) :
    BoundaryMod n M (chainBound n B) (D.fold u) := by
  induction hu with
  | zero => rw [show D.fold 0 = 0 from funext fun z => by simp [fold]]; exact BoundaryMod.zero
  | add _ _ ih jk => rw [D.fold_add]; exact ih.add jk
  | congr _ he ih => exact ih.congr (D.fold_congr he)
  | pair hp hg hb => exact D.fold_pair P hB hp hg hb
end Folder
end OddFour
