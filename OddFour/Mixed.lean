module

public import OddFour.Frame

@[expose] public section

/-! Two exits per mixed row. An oriented exit determines its row and
whether it is a forward or backward step in that row. -/
open SimpleGraph Set Function
namespace OddFour.Frame
open Copies
variable {A : Type*} [AddCommGroup A] {n : ℕ} (F : Frame A n)
variable {U T : Set (A × Fin n)} {b : Bool} {a : A}

def Mixed (U : Set (A × Fin n)) (b : Bool) (a : A) :=
  ∃ i j, F.pt b a i ∈ U ∧ F.pt b a j ∉ U

def Busy (U T : Set (A × Fin n)) (p : Bool × A) :=
  F.Mixed U p.1 p.2 ∧ ∀ i, F.pt p.1 p.2 i ∈ T

theorem mono_row (h : ¬ F.Mixed U b a) (i j : Fin n) :
    F.pt b a i ∈ U ↔ F.pt b a j ∈ U :=
  ⟨fun hi => by_contra fun hj => h ⟨i,j,hi,hj⟩,fun hj => by_contra fun hi => h ⟨j,i,hj,hi⟩⟩

private theorem transition (P : Fin n → Prop) {i j} (hi : P i) (hj : ¬ P j) :
    ∃ k, P k ∧ ¬ P (finRotate n k) := by
  by_contra! h
  obtain ⟨l,hl,rfl⟩ := rotate_reach i j
  apply hj
  clear hj hl
  induction l with
  | zero => exact hi
  | succ l ih => rw [iterate_succ_apply']; exact h _ ih

/-- `d=true` means the step from the inside endpoint to the outside one is forward. -/
def tag (p : Bool × A) (d : Bool) (e : (A × Fin n) × (A × Fin n)) : Prop :=
  F.row p.1 e.1 = p.2 ∧ F.row p.1 e.2 = p.2 ∧
  (if d then finRotate n e.1.2 = e.2.2 else finRotate n e.2.2 = e.1.2)

theorem tagged {p : Bool × A} (h : F.Busy U T p) (d : Bool) :
    ∃ e ∈ exits F.X U T, F.tag p d e := by
  obtain ⟨⟨i,j,hi,hj⟩,ht⟩ := h
  cases d
  · obtain ⟨k,hk,hl⟩ := transition (fun k => F.pt p.1 p.2 k ∉ U) hj (not_not.mpr hi)
    exact ⟨(_, _),⟨not_not.mp hl,(F.next _ _ k).symm,hk,ht k⟩,F.row_pt _ _ _,F.row_pt _ _ _,rfl⟩
  · obtain ⟨k,hk,hl⟩ := transition (fun k => F.pt p.1 p.2 k ∈ U) hi hj
    exact ⟨(_, _),⟨hk,F.next _ _ k,hl,ht _⟩,F.row_pt _ _ _,F.row_pt _ _ _,rfl⟩

theorem tag_unique {p q : Bool × A} {d c : Bool} {e : (A × Fin n) × (A × Fin n)}
    (he : F.X.Adj e.1 e.2) (h : F.tag p d e) (k : F.tag q c e) : p = q ∧ d = c := by
  have hb : p.1 = q.1 := by
    by_contra hn
    have ho : (!p.1) = q.1 := by revert hn; generalize p.1 = u; generalize q.1 = v; cases u <;> cases v <;> decide
    exact he.ne (F.meet (h.1.trans h.2.1.symm) (by rw [ho,k.1,k.2.1]))
  refine ⟨Prod.ext hb (by rw [← h.1,← k.1,hb]),?_⟩
  have bad (h₁ : finRotate n e.1.2 = e.2.2) (h₂ : finRotate n e.2.2 = e.1.2) : False :=
    turn_distinct F.large e.1.2 (h₁.trans ((finRotate n).eq_symm_apply.mpr h₂))
  cases d <;> cases c
  · rfl
  · exact (bad k.2.2 h.2.2).elim
  · exact (bad h.2.2 k.2.2).elim
  · rfl

theorem exits_finite (ht : T.Finite) : (exits F.X U T).Finite := by
  have hn (x : A × Fin n) : (F.X.neighborSet x).Finite :=
    finite_of_ncard_ne_zero (by rw [F.four]; decide)
  refine (ht.biUnion (fun x _ => (hn x).prod (Set.finite_singleton x))).subset ?_
  intro e he
  exact mem_iUnion₂.mpr ⟨e.2,he.2.2.2,he.2.1.symm,rfl⟩

theorem busy_bound (ht : T.Finite) (h : (exits F.X U T).ncard < 6)
    {p q r : Bool × A} (hp : F.Busy U T p) (hq : F.Busy U T q) (hr : F.Busy U T r)
    (hq' : q ≠ p) (hr' : r ≠ p) : q = r := by
  classical
  by_contra hne
  let L : Set (Bool × A) := {p,q,r}
  have hl : L.ncard = 3 := by simp [L,ncard_insert_of_notMem,hq'.symm,hr'.symm,hne]
  have busy (i : L) : F.Busy U T i.val := by
    rcases i with ⟨i,hi⟩
    rcases hi with rfl | rfl | rfl <;> assumption
  choose f hf hk using fun i : L × Bool => F.tagged (busy i.1) i.2
  have fi : Injective f := by
    intro i j he
    have hj := hk j
    rw [← he] at hj
    obtain ⟨e₁,e₂⟩ := F.tag_unique (hf i).2.1 (hk i) hj
    exact Prod.ext (Subtype.ext e₁) e₂
  have hh := ncard_le_ncard (show range f ⊆ exits F.X U T from by
    rintro _ ⟨i,rfl⟩; exact hf i) (F.exits_finite ht)
  rw [ncard_range_of_injective fi,Nat.card_prod,Nat.card_coe_set_eq,hl,
    Nat.card_eq_fintype_card,Fintype.card_bool] at hh
  omega

end OddFour.Frame
