module

public import OddFour.Local
public import OddFour.Cycle
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Tactic.Abel

@[expose] public section

/-! `finite.md`, lines 156–168. Two cyclic partitions of the same vertices.
We work on all pairs `(a,i)`; a ball stays in its own connected component.
The labels may lie in any additive commutative group. -/
open SimpleGraph Set Function
namespace OddFour
open Copies

structure Frame (A : Type*) (n : ℕ) where
  large : 5 ≤ n
  e : Fin n ↪ A

namespace Frame
variable {A : Type*} [AddCommGroup A] {n : ℕ} (F : Frame A n)

/-- `false` is the C family, `true` the D family. -/
def shift (b : Bool) (i : Fin n) : A := if b then F.e i else 0

def row (b : Bool) (x : A × Fin n) : A := x.1 + F.shift b x.2

def pt (b : Bool) (a : A) (i : Fin n) : A × Fin n := (a - F.shift b i,i)

def offset (b : Bool) (i : Fin n) := F.shift (!b) i - F.shift b i

@[simp] theorem row_pt (b : Bool) (a : A) (i : Fin n) : F.row b (F.pt b a i) = a :=
  sub_add_cancel _ _
@[simp] theorem pt_row (b : Bool) (x : A × Fin n) : F.pt b (F.row b x) x.2 = x := by
  simp [pt,row]
@[simp] theorem pt_index (b : Bool) (a : A) (i : Fin n) : (F.pt b a i).2 = i := rfl

theorem cross (b : Bool) (a : A) (i : Fin n) :
    F.row (!b) (F.pt b a i) = a + F.offset b i := by
  simp only [row,pt,offset]; abel

theorem switch (b : Bool) (a : A) (i : Fin n) :
    F.pt (!b) (a + F.offset b i) i = F.pt b a i := by
  rw [← F.cross]
  exact F.pt_row (!b) (F.pt b a i)

theorem offset_inj (b : Bool) : Injective (F.offset b) := by
  cases b <;> intro i j h <;> apply F.e.injective <;> simpa [offset,shift] using h

theorem meet {b : Bool} {x y : A × Fin n} (h : F.row b x = F.row b y)
    (h' : F.row (!b) x = F.row (!b) y) : x = y := by
  have aux (z : A × Fin n) : F.row (!b) z = F.row b z + F.offset b z.2 := by
    simpa only [pt_row] using F.cross b (F.row b z) z.2
  rw [aux,aux y,h] at h'
  have hi := F.offset_inj b (add_left_cancel h')
  exact (F.pt_row b x).symm.trans (by rw [h,hi,pt_row])

open scoped Fin.NatCast in
theorem rotate_iterate [NeZero n] (i : Fin n) (k : ℕ) :
    (finRotate n)^[k] i = i + (k : Fin n) := by
  induction k with
  | zero => simp
  | succ k ih => rw [iterate_succ_apply', ih, finRotate_apply, Nat.cast_succ, add_assoc]

theorem rotate_period (i : Fin n) : (finRotate n)^[n] i = i := by
  let := i.neZero
  simp [rotate_iterate,Fin.natCast_self]

theorem rotate_reach (i j : Fin n) : ∃ k < n, (finRotate n)^[k] i = j := by
  let := i.neZero
  exact ⟨(j-i).val,(j-i).isLt,by rw [rotate_iterate,Fin.cast_val_eq_self,add_sub_cancel]⟩

theorem turn_ne (hn : 5 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
  let := i.neZero
  rw [finRotate_apply]
  intro h
  have ho : (1 : Fin n) = 0 := add_left_cancel (h.trans (add_zero i).symm)
  have := congrArg Fin.val ho
  change 1 % n = 0 at this
  rw [Nat.mod_eq_of_lt (by omega)] at this
  omega

theorem turn_distinct (hn : 5 ≤ n) (i : Fin n) : finRotate n i ≠ (finRotate n).symm i := by
  let := i.neZero
  intro h
  have he : (finRotate n)^[2] i = i := by
    change finRotate n (finRotate n i) = i
    rw [h, Equiv.apply_symm_apply]
  rw [rotate_iterate] at he
  have hh := congrArg Fin.val (add_left_cancel (he.trans (add_zero i).symm))
  rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at hh
  omega

def X : SimpleGraph (A × Fin n) where
  Adj x y := (finRotate n x.2 = y.2 ∨ finRotate n y.2 = x.2) ∧
    ∃ b, F.row b x = F.row b y
  symm := ⟨by rintro x y ⟨h,b,hb⟩; exact ⟨h.symm,b,hb.symm⟩⟩
  loopless := ⟨fun x h => (turn_ne F.large x.2) (h.1.elim id id)⟩

theorem next (b : Bool) (a : A) (i : Fin n) :
    F.X.Adj (F.pt b a i) (F.pt b a (finRotate n i)) :=
  ⟨Or.inl rfl,b,by simp⟩

theorem four (x : A × Fin n) : (F.X.neighborSet x).ncard = 4 := by
  let idx (c : Bool) := if c then finRotate n x.2 else (finRotate n).symm x.2
  let f (p : Bool × Bool) := F.pt p.1 (F.row p.1 x) (idx p.2)
  have hadj (p : Bool × Bool) : F.X.Adj x (f p) := by
    refine ⟨?_,p.1,by simp [f]⟩
    change finRotate n x.2 = idx p.2 ∨ finRotate n (idx p.2) = x.2
    unfold idx
    split
    · exact .inl rfl
    · exact .inr (Equiv.apply_symm_apply _ _)
  have he : F.X.neighborSet x = range f := by
    ext y
    refine ⟨?_,by rintro ⟨p,rfl⟩; exact hadj p⟩
    rintro ⟨h,b,hb⟩
    rcases h with h|h
    · exact ⟨(b,true),by simp [f,idx,h,hb]⟩
    · exact ⟨(b,false),by change F.pt b (F.row b x) ((finRotate n).symm x.2) = y; rw [← h,hb,Equiv.symm_apply_apply,pt_row]⟩
  have hi : Injective idx := by
    rintro (_|_) (_|_) h
    · rfl
    · exact ((turn_distinct F.large x.2) h.symm).elim
    · exact ((turn_distinct F.large x.2) h).elim
    · rfl
  have hf : Injective f := by
    intro p q hpq
    have hr (u : Bool × Bool) : F.row u.1 x = F.row u.1 (f u) := by simp [f]
    apply Prod.ext
    · by_contra hne
      have hq : (!p.1) = q.1 := by revert hne; generalize p.1 = a; generalize q.1 = b; cases a <;> cases b <;> decide
      exact (hadj p).ne (F.meet (hr p) (by rw [hq,hpq]; exact hr q))
    · exact hi (congrArg Prod.snd hpq)
  rw [he,ncard_range_of_injective hf,Nat.card_eq_fintype_card]
  decide

end Frame
end OddFour
