module

public import OddFour.OddSelection
public import OddFour.Incidence

@[expose] public section

/-! Coordinates for a finite ball over a variable centre. Its vertices and
source darts are indexed by a fixed finite type, independent of the centre. -/
noncomputable section
open Complex Filter Set SimpleGraph Pentagon
open scoped Classical ComplexConjugate
namespace OddFour
open Copies
variable {n M R : ℕ} {g : Rigid}

def FreeAt (n M : ℕ) (z : ℂ) := Generic (motionGroup n M) (Empty.elim : Empty → Plane × Plane) (complexToPlane z)

theorem clean_free : ∀ᶠ z in clean n M, FreeAt n M z :=
  ⟨Empty,inferInstance,Empty.elim,by simp,fun _ h => h⟩

theorem clean_orbit {p : ℂ → Prop} (h : ∀ᶠ z in clean n M, p z) :
    ∀ᶠ z in clean n M, ∀ g ∈ motionGroup n M, p (act g z) := by
  obtain ⟨ι,hi,L,hL,hp⟩ := h
  exact ⟨ι,hi,L,hL,fun z hz g hg => hp _ (by simpa [act] using hz.map hg)⟩

theorem motion_mem (n M : ℕ) (i : Fin 4) : motions n M i ∈ motionGroup n M := by
  have ht := Parameters.turn_mem n M
  have hs := Parameters.reflect_mem n M
  fin_cases i
  · exact Subgroup.one_mem _
  · exact ht
  · exact hs
  · exact Subgroup.mul_mem _ hs ht

namespace Parameters
variable (P : Parameters n M) {x : Coord n}

abbrev Node (P : Parameters n M) (R : ℕ) := ↥(disk P.frame.X P.origin R)

instance finiteNode : Finite (P.Node R) := (P.frame.size P.origin R).1.to_subtype

def rootNode (P : Parameters n M) (R : ℕ) : P.Node R := ⟨P.origin,center_mem⟩

theorem accessible (h : x ∈ disk P.frame.X P.origin R) : P.frame.X.Reachable P.origin x := by
  induction R generalizing x with
  | zero => simp only [disk_zero,mem_singleton_iff] at h; rw [h]
  | succ r ih =>
    rcases Copies.back h with rfl|⟨y,hy,ha⟩
    · exact .refl _
    exact (ih hy).trans ha.reachable

def W (x : P.Node R) : Rigid := (P.word (P.accessible x.property)).choose

theorem W_mem (x : P.Node R) : P.W x ∈ motionGroup n M :=
  (P.word (P.accessible x.property)).choose_spec.1

theorem W_apply (x : P.Node R) (p : Plane) : P.W x p = atPoint M x.val p :=
  (P.word (P.accessible x.property)).choose_spec.2 p

def point (x : P.Node R) := act (P.W x)

@[simp] theorem plane_point (x : P.Node R) (z : ℂ) : complexToPlane (P.point x z) =
    atPoint M x.val (complexToPlane z) := by simp [point,act,P.W_apply]

@[simp] theorem point_root (z : ℂ) : P.point (P.rootNode R) z = z := by
  apply complexToPlane.injective; rw [P.plane_point,rootNode]; exact P.at_origin _

def src (x : P.Node R) (i : Fin 4) : Rigid := (motions n M i)⁻¹ * P.W x

theorem src_mem (x : P.Node R) (i : Fin 4) : P.src x i ∈ motionGroup n M :=
  Subgroup.mul_mem _ (Subgroup.inv_mem _ (motion_mem _ _ _)) (P.W_mem x)

@[simp] theorem plane_src (x : P.Node R) (i : Fin 4) (z : ℂ) : complexToPlane (act (P.src x i) z) =
    preimages n M (atPoint M x.val (complexToPlane z)) i := by
  rw [preimages_eq_inv]; simp [act,src,P.W_apply]

theorem W_bound (x : P.Node R) : reach M (P.W x) ≤ R := by
  induction R with
  | zero =>
    have e : x.val = P.origin := by simpa only [disk_zero,mem_singleton_iff] using x.property
    rw [reach,act,P.W_apply,e,P.at_origin]; simp [scaleNorm]
  | succ r ih =>
    rcases Copies.back x.property with he|⟨y,hy,ha⟩
    · rw [reach,act,P.W_apply,he,P.at_origin]; simp [scaleNorm]; positivity
    obtain ⟨b,d,hd⟩ := P.neighbors ha
    let u : P.Node r := ⟨y,hy⟩
    have he : P.W x = move n M b d * P.W u := by
      apply IsometryEquiv.ext; intro p
      rw [P.W_apply,hd,P.at_nbr,IsometryEquiv.mul_apply,P.W_apply]
    have hb : reach M (move n M b d) ≤ 1 := by
      have hs : reach M reflectIsometry ≤ 0 := (Short.mirror n M).bound
      have ht := (Short.goStep P).bound
      have hi : reach M (turn n M)⁻¹ ≤ 1 := by rwa [reach_inv]
      have hf : reach M (forward n M b) ≤ 1 := by
        cases b
        · exact ht
        change reach M (reflectIsometry * (turn n M)⁻¹ * reflectIsometry) ≤ 1
        linarith [reach_mul M reflectIsometry (turn n M)⁻¹,
          reach_mul M (reflectIsometry * (turn n M)⁻¹) reflectIsometry]
      cases d <;> simpa [move] using hf
    rw [he,Nat.cast_succ,add_comm]
    exact (reach_mul _ _ _).trans (add_le_add hb (ih u))

theorem point_bound (x : P.Node R) (z : ℂ) : scaleNorm M (P.point x z) ≤ R + scaleNorm M z :=
  (scale_act _ _).trans (add_le_add_left (P.W_bound x) _)
end Parameters
end OddFour
