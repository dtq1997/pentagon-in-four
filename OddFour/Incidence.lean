module

public import OddFour.Sources

@[expose] public section

/-! Each original point determines a unique unoriented edge, and conversely
no two source points give the same edge in a generic orbit. -/
noncomputable section
open Pentagon SimpleGraph Set
namespace OddFour.Parameters
open Copies
variable {n M : ℕ} {ι : Type*} {L : ι → Plane × Plane} (P : Parameters n M)
variable {x y : Coord n} {p : Plane}

def represents (z q : Plane) : Prop := z = q ∨ z = reflectIsometry q

theorem unique_rep (hp : Generic (motionGroup n M) L p)
    (hx : P.frame.X.Reachable P.origin x) (hy : P.frame.X.Reachable P.origin y)
    {q : Plane} (h : represents q (atPoint M x p)) (k : represents q (atPoint M y p)) : x = y := by
  have hf := P.free hp hx hy
  rcases h with rfl | rfl <;> rcases k with h|h
  · exact hf.1.mp h
  · exact (hf.2 h).elim
  · exact ((P.free hp hy hx).2 h.symm).elim
  · exact hf.1.mp (reflectIsometry.injective h)

theorem endpoints (x : Coord n) (p : Plane) (i : Fin 4) :
    let z := preimages n M (atPoint M x p) i
    let a := atPoint M x p
    let b := atPoint M (P.neighbor x i) p
    (represents z a ∧ represents (turn n M z) b) ∨
    (represents z b ∧ represents (turn n M z) a) := by
  unfold neighbor
  rw [P.at_nbr]
  fin_cases i <;> simp [represents,preimages,family,direction,reflectIsometry_involutive]

theorem source_equal (hp : Generic (motionGroup n M) L p)
    (hx : P.frame.X.Reachable P.origin x) (hy : P.frame.X.Reachable P.origin y)
    (i j : Fin 4) :
    preimages n M (atPoint M x p) i = preimages n M (atPoint M y p) j ↔
      (x = y ∧ i = j) ∨ (y = P.neighbor x i ∧ j = reverse i) := by
  constructor
  · intro he
    have h := P.endpoints x p i
    have k := P.endpoints y p j
    dsimp only at h k
    rw [← he] at k
    have hu := hx.trans (P.neighbor_adj x i).reachable
    have hv := hy.trans (P.neighbor_adj y j).reachable
    have same (h₁ : x = y) (h₂ : P.neighbor x i = P.neighbor y j) : x = y ∧ i = j :=
      ⟨h₁,P.neighbor_inj x (by rwa [← h₁] at h₂)⟩
    have rev (h₁ : y = P.neighbor x i) (h₂ : x = P.neighbor y j) :
        y = P.neighbor x i ∧ j = reverse i := by
      refine ⟨h₁,P.neighbor_inj y ?_⟩
      rw [← h₂,h₁,P.back_neighbor]
    rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rcases k with ⟨k₁,k₂⟩|⟨k₁,k₂⟩
    · exact .inl (same (P.unique_rep hp hx hy h₁ k₁) (P.unique_rep hp hu hv h₂ k₂))
    · exact .inr (rev (P.unique_rep hp hy hu k₂ h₂) (P.unique_rep hp hx hv h₁ k₁))
    · exact .inr (rev (P.unique_rep hp hy hu k₁ h₁) (P.unique_rep hp hx hv h₂ k₂))
    · exact .inl (same (P.unique_rep hp hx hy h₂ k₂) (P.unique_rep hp hu hv h₁ k₁))
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rfl
    · exact (P.same_source _ _ _).symm

/-- A generic point over a word is the source of one of the four darts of
its mirror pair. The preceding equivalence describes exactly its two darts. -/
theorem source_exists {g : Plane ≃ᵢ Plane} (hg : g ∈ motionGroup n M) (p : Plane) :
    ∃ x, P.frame.X.Reachable P.origin x ∧ ∃ i, preimages n M (atPoint M x p) i = g p := by
  obtain ⟨x,hx,h|h⟩ := P.represent hg
  · exact ⟨x,hx,0,(h p).symm⟩
  · exact ⟨x,hx,2,(h p).symm⟩

end OddFour.Parameters
