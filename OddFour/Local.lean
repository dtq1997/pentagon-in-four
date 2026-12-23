module

public import OddFour.Balls

@[expose] public section

/-! Local modification: retain every edge with at least one end outside the ball. -/
open SimpleGraph Set
namespace OddFour.Copies
variable {V : Type*} {X E F : SimpleGraph V} {m j : ℕ} {r : ℕ → ℕ} {S : Set V}

/-- Restrict the edges without changing the type of vertices. -/
def inside (E : SimpleGraph V) (S : Set V) : SimpleGraph V where
  Adj a b := E.Adj a b ∧ a ∈ S ∧ b ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem inside_support : (inside E S).support ⊆ S := by
  rintro _ ⟨_,h⟩
  exact h.2.1

theorem inside_full {x : V} (hx : x ∈ S) (he : E.neighborSet x ⊆ S) :
    (inside E S).neighborSet x = E.neighborSet x :=
  Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h,hx,he h⟩⟩

/-- `F` replaces only the internal edges. -/
def patch (E F : SimpleGraph V) (S : Set V) : SimpleGraph V := F ⊔ (E \ inside E S)

theorem patch_out {x y : V} (hf : F.support ⊆ S) (ho : ¬ (x ∈ S ∧ y ∈ S)) :
    (patch E F S).Adj x y ↔ E.Adj x y := by
  change F.Adj x y ∨ (E.Adj x y ∧ ¬ (E.Adj x y ∧ x ∈ S ∧ y ∈ S)) ↔ _
  exact ⟨fun h => h.elim (fun e => (ho ⟨hf e.mem_support_left,hf e.mem_support_right⟩).elim)
    And.left, fun h => .inr ⟨h,fun e => ho e.2⟩⟩

theorem patch_count (hE : E ≤ X) (hF : F ≤ X) (hf : F.support ⊆ S)
    (x : V) (hfin : (X.neighborSet x).Finite) :
    ((patch E F S).neighborSet x).ncard = (F.neighborSet x).ncard +
      ((E \ inside E S).neighborSet x).ncard := by
  refine ncard_union_eq (s := F.neighborSet x) (t := (E \ inside E S).neighborSet x) ?_ (hfin.subset (fun _ h => hF h)) (hfin.subset (fun _ h => hE h.1))
  apply Set.disjoint_left.mpr
  intro y hy he
  have h : F.Adj x y := hy
  exact he.2 ⟨he.1,hf h.mem_support_left,hf h.mem_support_right⟩

/-- The precise local conclusion of `finite.md` lines 153–155. -/
def Lowers (X E F : SimpleGraph V) (x : V) (R : ℕ) : Prop :=
  F ≤ X ∧ (F.neighborSet x).ncard = 1 ∧
  (∀ y, ∃ k : ℕ, (E.neighborSet y).ncard = (F.neighborSet y).ncard + 2*k) ∧
  ∀ a b, ¬ (a ∈ disk X x R ∧ b ∈ disk X x R) → (F.Adj a b ↔ E.Adj a b)

/-- Local degree reduction uses a volume bound at a single scale, not a
polynomial-growth hypothesis on the graph. -/
theorem Bounds.local_reduction {x : V} (H : Bounds X x m j r)
    (hE : E ≤ X) (hx : (E.neighborSet x).ncard = 3)
    (hpos : ∀ y ∈ disk X x (r j), 0 < (E.neighborSet y).ncard) :
    ∃ F : SimpleGraph V, Lowers X E F x (r j+1) := by
  let S := disk X x (r j+1)
  let D := inside E S
  have hd : D ≤ X := fun _ _ h => hE h.1
  have full (y : V) (hy : y ∈ disk X x (r j)) : D.neighborSet y = E.neighborSet y :=
    inside_full (enlarge (Nat.le_succ _) hy) (fun _ he => step hy (hE he))
  have hc := full x center_mem
  obtain ⟨F,hF,hsub,hxF,hdeg⟩ := H.reduce_internal hd inside_support (by rw [hc,hx])
    (fun y hy => by rw [full y hy]; exact hpos y hy)
  have hf : F.support ⊆ S := hsub.trans inside_support
  have eq : patch E D S = E := by
    ext a b
    change (E.Adj a b ∧ a ∈ S ∧ b ∈ S) ∨
      (E.Adj a b ∧ ¬ (E.Adj a b ∧ a ∈ S ∧ b ∈ S)) ↔ E.Adj a b
    tauto
  have deg (y : V) : ∃ k : ℕ, (E.neighborSet y).ncard =
      ((patch E F S).neighborSet y).ncard + 2*k := by
    have hfin : (X.neighborSet y).Finite := Set.finite_of_ncard_ne_zero (by rw [H.four];decide)
    have h₁ := patch_count hE hd (S := S) inside_support y hfin
    rw [eq] at h₁
    obtain ⟨k,hk⟩ := hdeg y
    exact ⟨k,by rw [h₁,hk,patch_count hE hF hf y hfin,add_right_comm]⟩
  refine ⟨patch E F S, sup_le hF (le_trans sdiff_le hE),?_,deg,fun _ _ h => patch_out hf h⟩
  have hfin : (X.neighborSet x).Finite := Set.finite_of_ncard_ne_zero (by rw [H.four];decide)
  have h₁ := patch_count hE hd (S := S) inside_support x hfin
  rw [eq,hc] at h₁
  rw [patch_count hE hF hf x hfin,hxF]
  exact add_eq_left.mpr (add_left_cancel (h₁.symm.trans (add_zero _).symm))

end OddFour.Copies
