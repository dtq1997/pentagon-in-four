module

public import OddFour.Free
public import OddFour.Six

@[expose] public section

/-! Each incident edge is indexed by a unique original source. The index
order is the one used in `preimageCount`, including the reversed D direction. -/
noncomputable section
open Pentagon SimpleGraph Set Function
open scoped Classical
namespace OddFour.Parameters
open Copies
variable {n M : ℕ} (P : Parameters n M) {x y : Coord n}

def family : Fin 4 → Bool := ![false,false,true,true]
def direction : Fin 4 → Bool := ![true,false,false,true]
def reverse : Fin 4 → Fin 4 := ![1,0,3,2]

def neighbor (x : Coord n) (i : Fin 4) := P.nbr x (family i) (direction i)

theorem neighbor_adj (x : Coord n) (i : Fin 4) : P.frame.X.Adj x (P.neighbor x i) :=
  P.adj_nbr _ _ _

theorem neighbor_surj (h : P.frame.X.Adj x y) : ∃ i, P.neighbor x i = y := by
  obtain ⟨b,d,rfl⟩ := P.neighbors h
  cases b <;> cases d
  · exact ⟨1,rfl⟩
  · exact ⟨0,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

theorem neighbor_inj (x : Coord n) : Injective (P.neighbor x) := by
  let f (i : Fin 4) : P.frame.X.neighborSet x := ⟨P.neighbor x i,P.neighbor_adj x i⟩
  have hs : Surjective f := by
    rintro ⟨y,hy⟩
    obtain ⟨i,hi⟩ := P.neighbor_surj hy
    exact ⟨i,Subtype.ext hi⟩
  have hc : Nat.card (Fin 4) = Nat.card (P.frame.X.neighborSet x) := by
    rw [Nat.card_coe_set_eq,P.frame.four,Nat.card_eq_fintype_card,Fintype.card_fin]
  exact fun _ _ he => ((Nat.bijective_iff_surjective_and_card f).mpr ⟨hs,hc⟩).1 (Subtype.ext he)

@[simp] theorem back_nbr (x : Coord n) (b d : Bool) : P.nbr (P.nbr x b d) b (!d) = x := by
  cases d <;> simp only [nbr,Frame.row_pt,Frame.pt_index,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,↓reduceIte,Equiv.symm_apply_apply,Equiv.apply_symm_apply,Frame.pt_row]

@[simp] theorem back_neighbor (x : Coord n) (i : Fin 4) :
    P.neighbor (P.neighbor x i) (reverse i) = x := by
  have h₁ : family (reverse i) = family i := by fin_cases i <;> rfl
  have h₂ : direction (reverse i) = !(direction i) := by fin_cases i <;> rfl
  simp only [neighbor,h₁,h₂,P.back_nbr]

theorem same_source (x : Coord n) (i : Fin 4) (p : Plane) :
    preimages n M (atPoint M (P.neighbor x i) p) (reverse i) = preimages n M (atPoint M x p) i := by
  unfold neighbor
  rw [P.at_nbr]
  fin_cases i <;> simp [family,direction,reverse,preimages,reflectIsometry_involutive]

/-- Pull an arbitrary selection of original points back to the coordinate graph. -/
def selected (Z : Set Plane) (p : Plane) : SimpleGraph (Coord n) where
  Adj x y := ∃ i, P.neighbor x i = y ∧ preimages n M (atPoint M x p) i ∈ Z
  symm := ⟨by
    rintro x _ ⟨i,rfl,hi⟩
    exact ⟨reverse i,P.back_neighbor x i,by rw [P.same_source];exact hi⟩⟩
  loopless := ⟨by
    rintro x ⟨i,hi,_⟩
    exact (P.neighbor_adj x i).ne hi.symm⟩

theorem selected_le (Z : Set Plane) (p : Plane) : P.selected Z p ≤ P.frame.X := by
  rintro x _ ⟨i,rfl,_⟩
  exact P.neighbor_adj _ _

theorem selected_iff (Z : Set Plane) (p : Plane) (x : Coord n) (i : Fin 4) :
    (P.selected Z p).Adj x (P.neighbor x i) ↔ preimages n M (atPoint M x p) i ∈ Z := by
  refine ⟨?_,fun hi => ⟨i,rfl,hi⟩⟩
  rintro ⟨j,hj,h⟩
  rwa [← P.neighbor_inj x hj]

theorem degree_eq_count (Z : Set Plane) (p : Plane) (x : Coord n) :
    ((P.selected Z p).neighborSet x).ncard = preimageCount n M Z (atPoint M x p) := by
  let s := Finset.univ.filter fun i => preimages n M (atPoint M x p) i ∈ Z
  have he : (P.selected Z p).neighborSet x = P.neighbor x '' (s : Set (Fin 4)) := by
    ext y
    simp only [mem_neighborSet,selected,mem_image,Finset.mem_coe,s,Finset.mem_filter,
      Finset.mem_univ,true_and,and_comm]
  rw [he,ncard_image_of_injective _ (P.neighbor_inj x),ncard_coe_finset]
  rfl

/-- The radius precedes M. Only the upper bound on the support of defects
and the perimeter construction will constrain the scale. -/
theorem uniform_lower (ho : Odd n) :
    ∃ R : ℕ, 12*n < R ∧ ∀ (M : ℕ) (P : Parameters n M) (Z : Set Plane) (p : Plane),
      preimageCount n M Z p = 3 →
      (∀ x ∈ disk P.frame.X P.origin R, 0 < preimageCount n M Z (atPoint M x p)) →
      ∃ H, Lowers P.frame.X (P.selected Z p) H P.origin R := by
  obtain ⟨R,hR,h⟩ := Frame.lower (A := ℂ) ho
  refine ⟨R,hR,?_⟩
  intro M P Z p hp hall
  apply h P.frame P.origin _ (P.selected_le Z p)
  · rw [P.degree_eq_count,P.at_origin,hp]
  · intro x hx
    rw [P.degree_eq_count]
    exact hall x hx

end OddFour.Parameters
