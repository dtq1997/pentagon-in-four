module

public import OddFour.Turn
public import OddFour.Frame

@[expose] public section

/-! `finite.md`, lines 32–38, 156–164. The connected component of the
identity coordinate is precisely the orbit of the orientation-preserving
words. At a generic base point reflection identifies no two of its vertices. -/
noncomputable section
open Complex Pentagon SimpleGraph Set
open scoped ComplexConjugate
namespace OddFour.Parameters
open Copies
variable {n M : ℕ} (P : Parameters n M)

def frame : Frame ℂ n := ⟨P.large,⟨offset n M,P.offset_injective⟩⟩

abbrev Coord (n : ℕ) := ℂ × Fin n

def origin : Coord n := (pivot n M, ⟨0,by have := P.large; omega⟩)

def atPoint (M : ℕ) (x : Coord n) (p : Plane) : Plane :=
  complexToPlane (pivot n M + rot n ^ x.2.val * (complexToPlane.symm p - x.1))

@[simp] theorem at_origin (p : Plane) : atPoint M P.origin p = p := by
  simp [atPoint,origin]

/-- A positive step on a D row is `S G⁻¹ S`, not `S G S`. -/
def forward (n M : ℕ) (b : Bool) : Plane ≃ᵢ Plane :=
  if b then reflectIsometry * (turn n M)⁻¹ * reflectIsometry else turn n M

theorem turn_mem (n M : ℕ) : turn n M ∈ motionGroup n M := Subgroup.subset_closure (by simp)
theorem reflect_mem (n M : ℕ) : reflectIsometry ∈ motionGroup n M :=
  Subgroup.subset_closure (by simp)

theorem forward_mem (n M : ℕ) (b : Bool) : forward n M b ∈ motionGroup n M := by
  cases b
  · exact turn_mem _ _
  · exact (motionGroup n M).mul_mem ((motionGroup n M).mul_mem (reflect_mem _ _)
      ((motionGroup n M).inv_mem (turn_mem _ _))) (reflect_mem _ _)

theorem forward_true (z : ℂ) : forward n M true (complexToPlane z) =
    complexToPlane (conj (pivot n M) + rot n * (z - conj (pivot n M))) := by
  have h : (turn n M)⁻¹ (complexToPlane (conj z)) =
      complexToPlane (pivot n M + (rot n)⁻¹ * (conj z - pivot n M)) := by
    apply (turn n M).injective
    rw [IsometryEquiv.apply_inv_self,turn_complex,add_sub_cancel_left,← mul_assoc,
      mul_inv_cancel₀ (rot_ne _),one_mul,add_sub_cancel]
  change reflectIsometry ((turn n M)⁻¹ (reflectIsometry (complexToPlane z))) = _
  rw [reflect_complex,h,reflect_complex]
  simp

theorem at_row (b : Bool) (a : ℂ) (i : Fin n) (p : Plane) :
    atPoint M (P.frame.pt b a i) p = complexToPlane
      ((if b then conj (pivot n M) else pivot n M) +
      rot n ^ i.val * (complexToPlane.symm p - a)) := by
  cases b
  · simp [atPoint,Frame.pt,Frame.shift]
  · simp only [atPoint,Frame.pt,Frame.shift,↓reduceIte,frame, Function.Embedding.coeFn_mk,offset]
    congr 1
    rw [sub_sub_eq_add_sub,add_sub_right_comm,mul_add,mul_div_cancel₀ _ (pow_ne_zero _ (rot_ne _))]
    ring

theorem at_next (b : Bool) (a : ℂ) (i : Fin n) (p : Plane) :
    atPoint M (P.frame.pt b a (finRotate n i)) p = forward n M b (atPoint M (P.frame.pt b a i) p) := by
  rw [P.at_row,P.at_row,P.successive]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte,forward,turn_complex,add_sub_cancel_left,mul_assoc]
  · rw [forward_true]
    simp only [↓reduceIte,add_sub_cancel_left,mul_assoc]

/-- A label for each oriented step. -/
def move (n M : ℕ) (b d : Bool) := if d then forward n M b else (forward n M b)⁻¹

theorem move_mem (n M : ℕ) (b d : Bool) : move n M b d ∈ motionGroup n M := by
  cases d
  · exact (motionGroup n M).inv_mem (forward_mem _ _ _)
  · exact forward_mem _ _ _

def nbr (x : Coord n) (b d : Bool) : Coord n :=
  P.frame.pt b (P.frame.row b x) (if d then finRotate n x.2 else (finRotate n).symm x.2)

theorem adj_nbr (x : Coord n) (b d : Bool) : P.frame.X.Adj x (P.nbr x b d) := by
  refine ⟨?_,b,(P.frame.row_pt _ _ _).symm⟩
  cases d
  · exact .inr ((finRotate n).apply_symm_apply _)
  · exact .inl rfl

theorem neighbors {x y : Coord n} (ha : P.frame.X.Adj x y) : ∃ b d, y = P.nbr x b d := by
  obtain ⟨h,b,hb⟩ := ha
  rcases h with h|h
  · refine ⟨b,true,?_⟩
    unfold nbr
    rw [hb,h,ite_eq_left rfl,Frame.pt_row]
  · refine ⟨b,false,?_⟩
    change y = P.frame.pt b (P.frame.row b x) ((finRotate n).symm x.2)
    rw [hb,← h,Equiv.symm_apply_apply,Frame.pt_row]

theorem at_nbr (x : Coord n) (b d : Bool) (p : Plane) :
    atPoint M (P.nbr x b d) p = move n M b d (atPoint M x p) := by
  cases d
  · apply (forward n M b).injective
    change forward n M b (atPoint M (P.frame.pt b _ ((finRotate n).symm x.2)) p) =
      forward n M b ((forward n M b)⁻¹ _)
    rw [IsometryEquiv.apply_inv_self,← P.at_next,Equiv.apply_symm_apply,Frame.pt_row]
  · change atPoint M (P.frame.pt b _ (finRotate n x.2)) p = forward n M b _
    rw [P.at_next,Frame.pt_row]

theorem word {x : Coord n} (hx : P.frame.X.Reachable P.origin x) :
    ∃ g ∈ motionGroup n M, ∀ p, g p = atPoint M x p := by
  rw [reachable_iff_reflTransGen] at hx
  induction hx with
  | refl => exact ⟨1,(motionGroup n M).one_mem,fun p => (P.at_origin p).symm⟩
  | @tail x y _ h ih =>
    obtain ⟨b,d,rfl⟩ := P.neighbors h
    obtain ⟨g,hg,he⟩ := ih
    exact ⟨move n M b d * g,(motionGroup n M).mul_mem (move_mem _ _ _ _) hg,
      fun p => by rw [IsometryEquiv.mul_apply,he,P.at_nbr]⟩

end OddFour.Parameters
