module

public import OddFour.Bonds
public import OddFour.Free

@[expose] public section

/-! `finite.md` lines 115–136. Paths are words with bounds on the actual
intermediate positions, not bounds on word length. We keep the factors as
isometries so that a single path transports a whole patch. -/
noncomputable section
open Complex Pentagon
open scoped ComplexConjugate
namespace OddFour
variable {n M : ℕ} {g h : Rigid} {a b : ℂ} {c d C : ℝ}

def scaleNorm (M : ℕ) (z : ℂ) := ‖z‖ * M

def reach (M : ℕ) (g : Rigid) := scaleNorm M (act g 0)

def tr (a : ℂ) : Rigid := IsometryEquiv.addRight (complexToPlane a)

theorem act_ext (he : ∀ z, act g z = act h z) : g = h := by
  apply IsometryEquiv.ext
  intro p
  obtain ⟨z,rfl⟩ := complexToPlane.surjective p
  exact complexToPlane.symm.injective (he z)

@[simp] theorem act_tr (a z : ℂ) : act (tr a) z = z + a := by
  change complexToPlane.symm (complexToPlane z + complexToPlane a) = _
  simp [← map_add]

@[simp] theorem tr_zero : tr 0 = 1 := act_ext fun z => by simp
@[simp] theorem tr_neg (a : ℂ) : tr (-a) = (tr a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  exact act_ext fun z => by simp [act_mul]

theorem tr_add (a b : ℂ) : tr (a+b) = tr a * tr b :=
  act_ext fun z => by simp only [act_mul,act_tr]; abel

theorem act_dist (g : Rigid) (z w : ℂ) : dist (act g z) (act g w) = dist z w := by
  rw [act,act,complexToPlane.symm.isometry.dist_eq,g.dist_eq,complexToPlane.isometry.dist_eq]

theorem scale_act (g : Rigid) (z : ℂ) : scaleNorm M (act g z) ≤ reach M g + scaleNorm M z := by
  have h := dist_triangle (act g z) (act g 0) 0
  rw [act_dist,dist_zero_right,dist_zero_right,dist_zero_right,add_comm] at h
  unfold reach scaleNorm
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

@[simp] theorem reach_one (M : ℕ) : reach M 1 = 0 := by simp [reach,scaleNorm]
@[simp] theorem reach_inv (M : ℕ) (g : Rigid) : reach M g⁻¹ = reach M g := by
  have h := act_dist g (act g⁻¹ 0) 0
  rw [act_inv',dist_zero_left,dist_zero_right] at h
  simp only [reach,scaleNorm,h]

theorem reach_mul (M : ℕ) (g h : Rigid) : reach M (g*h) ≤ reach M g + reach M h := by
  rw [reach,act_mul]; exact scale_act _ _

/-- Only a turn contributes an edge. Its starting motion must be bounded. -/
inductive Route (n M : ℕ) (C : ℝ) : Rigid → Rigid → Prop
  | refl (g : Rigid) : Route n M C g g
  | turnStep {g : Rigid} (hg : g ∈ motionGroup n M) (hb : reach M g ≤ C) : Route n M C g (turn n M * g)
  | mirror {g : Rigid} (hg : g ∈ motionGroup n M) : Route n M C g (reflectIsometry * g)
  | symm {g h : Rigid} (p : Route n M C g h) : Route n M C h g
  | trans {g h k : Rigid} (p : Route n M C g h) (q : Route n M C h k) : Route n M C g k

structure Short (n M : ℕ) (c : ℝ) (g : Rigid) : Prop where
  mem : g ∈ motionGroup n M
  bound : reach M g ≤ c
  path : ∀ {h : Rigid} {C : ℝ}, h ∈ motionGroup n M → c + reach M h ≤ C → Route n M C h (g*h)

namespace Short

theorem nonneg (hg : Short n M c g) : 0 ≤ c := le_trans (by unfold reach scaleNorm; positivity) hg.bound

theorem mono (hg : Short n M c g) (hc : c ≤ d) : Short n M d g :=
  ⟨hg.mem,hg.bound.trans hc,fun hh hb => hg.path hh ((add_le_add_left hc _).trans hb)⟩

theorem one (n M : ℕ) : Short n M 0 1 := by
  refine ⟨Subgroup.one_mem _,(reach_one _).le,?_⟩
  intro h C _ _
  rw [one_mul]; exact .refl _

theorem mirror (n M : ℕ) : Short n M 0 reflectIsometry :=
  ⟨Parameters.reflect_mem _ _,by simp [reach,scaleNorm],fun hg _ => .mirror hg⟩

theorem goStep (P : Parameters n M) : Short n M 1 (turn n M) := by
  refine ⟨Parameters.turn_mem _ _,?_,fun hg hb => .turnStep hg (by linarith)⟩
  have h : ‖delta n M‖ = height n M := by
    have he : delta n M = (height n M : ℂ) * I := Complex.ext
      (by simp [(delta_parts P.large M).1]) (by simp [(delta_parts P.large M).2])
    rw [he,norm_mul,norm_I,mul_one,norm_real,Real.norm_of_nonneg (height_pos P.large P.pos).le]
  simpa only [reach,scaleNorm,act_turn,go_eq,zero_sub,norm_mul,norm_rot,one_mul,norm_neg,h]
    using P.height_bound

theorem mul (hg : Short n M c g) (hh : Short n M d h) : Short n M (c+d) (g*h) := by
  refine ⟨Subgroup.mul_mem _ hg.mem hh.mem,(reach_mul _ _ _).trans (add_le_add hg.bound hh.bound),?_⟩
  intro k C hk hb
  rw [mul_assoc]
  exact (hh.path hk (by linarith [hg.nonneg])).trans
    (hg.path (Subgroup.mul_mem _ hh.mem hk) (by linarith [reach_mul M h k,hh.bound]))

theorem inv (hg : Short n M c g) : Short n M (c+c) g⁻¹ := by
  refine ⟨Subgroup.inv_mem _ hg.mem,by rw [reach_inv]; linarith [hg.nonneg,hg.bound],?_⟩
  intro k C hk hb
  have h := reach_mul M g⁻¹ k
  rw [reach_inv] at h
  have p := hg.path (C := C) (Subgroup.mul_mem _ (Subgroup.inv_mem _ hg.mem) hk)
    (by linarith [hg.bound])
  rwa [mul_inv_cancel_left,← show Route n M C k (g⁻¹*k) ↔ Route n M C (g⁻¹*k) k from
    ⟨Route.symm,Route.symm⟩] at p

theorem turns (P : Parameters n M) (i : ℕ) : Short n M i (turn n M ^ i) := by
  induction i with
  | zero => rw [pow_zero,Nat.cast_zero]; exact one _ _
  | succ i ih => rw [pow_succ,Nat.cast_succ]; exact ih.mul (goStep P)
end Short
end OddFour
