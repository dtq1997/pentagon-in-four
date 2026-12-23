module

public import OddFour.Mixed

@[expose] public section

/-! `finite.md`, lines 169–186. Bypass the only other possible mixed row.
The same argument applies with the two families interchanged. -/
open SimpleGraph Set Function
namespace OddFour.Frame
open Copies
variable {A : Type*} [AddCommGroup A] {n : ℕ} (F : Frame A n)
variable {U T : Set (A × Fin n)} {b : Bool} {a : A} {x : A × Fin n} {r : ℕ}

/-- Every point on the same row is reached in fewer than n steps. -/
theorem along (hx : x ∈ disk F.X (F.pt b a x.2) r) (i : Fin n) :
    F.pt b a i ∈ disk F.X x (r+n) := by
  obtain ⟨k,hk,rfl⟩ := rotate_reach x.2 i
  have h : F.pt b a x.2 ∈ disk F.X x r := by
    change F.X.edist x _ ≤ _ at hx
    exact (edist_comm (G := F.X)).trans_le hx
  have hstep (l : ℕ) : F.pt b a ((finRotate n)^[l] x.2) ∈ disk F.X x (r+l) := by
    induction l with
    | zero => exact h
    | succ l ih => rw [iterate_succ_apply']; exact step ih (F.next _ _ _)
  exact enlarge (by omega) (hstep k)

theorem row_near {y : A × Fin n} (hy : y ∈ disk F.X x r)
    (he : F.row b y = a) (i : Fin n) : F.pt b a i ∈ disk F.X x (r+n) := by
  subst a
  apply around hy
  simpa only [Nat.zero_add] using F.along (x := y) (a := F.row b y) (b := b) (r := 0)
    (by rw [pt_row]; exact center_mem) i

private theorem avoid (hn : 5 ≤ n) (i j k l : Fin n) :
    ∃ u : Fin n, u ≠ i ∧ u ≠ j ∧ u ≠ k ∧ u ≠ l := by
  by_contra! h
  have hs : (Finset.univ : Finset (Fin n)) ⊆ {i,j,k,l} := by
    intro u _
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hi : u = i
    · exact .inl hi
    by_cases hj : u = j
    · exact .inr (.inl hj)
    by_cases hk : u = k
    · exact .inr (.inr (.inl hk))
    exact .inr (.inr (.inr (h u hi hj hk)))
  have hc := Finset.card_le_card hs
  rw [Finset.card_univ,Fintype.card_fin] at hc
  have := Finset.card_insert_le i ({j,k,l} : Finset (Fin n))
  have := Finset.card_insert_le j ({k,l} : Finset (Fin n))
  have := Finset.card_insert_le k ({l} : Finset (Fin n))
  have := Finset.card_singleton l
  omega

/-- At most two forbidden offsets in addition to the end indices. -/
theorem bypass (b : Bool) (a : A) (i j : Fin n) (q : Bool × A) :
    ∃ k : Fin n, k ≠ i ∧ k ≠ j ∧
      (b,a + F.offset b i - F.offset b k) ≠ q ∧
      (b,a + F.offset b j - F.offset b k) ≠ q ∧
      (!b,a + F.offset b i - F.offset b k + F.offset b j) ≠ q := by
  let _ : Nonempty (Fin n) := ⟨i⟩
  let g := invFun (F.offset b)
  have hg : LeftInverse g (F.offset b) := leftInverse_invFun (F.offset_inj b)
  have aux (v : A) {k : Fin n} (he : k ≠ g (v - q.2)) : v - F.offset b k ≠ q.2 := by
    intro h
    apply he
    rw [← h,sub_sub_cancel,hg k]
  by_cases hb : b = q.1
  · obtain ⟨k,hki,hkj,h₁,h₂⟩ := avoid F.large i j (g (a+F.offset b i-q.2))
      (g (a+F.offset b j-q.2))
    refine ⟨k,hki,hkj,fun e => aux _ h₁ (congrArg Prod.snd e),
      fun e => aux _ h₂ (congrArg Prod.snd e),fun e => ?_⟩
    have h := (congrArg Prod.fst e).trans hb.symm
    exact Bool.not_ne_self _ h
  · obtain ⟨k,hki,hkj,h₁,_⟩ := avoid F.large i j (g (a+F.offset b i+F.offset b j-q.2)) i
    refine ⟨k,hki,hkj,fun e => hb (congrArg Prod.fst e),fun e => hb (congrArg Prod.fst e),?_⟩
    rw [sub_add_eq_add_sub]
    exact fun e => aux _ h₁ (congrArg Prod.snd e)

/-- All monochromatic rows meeting a given mixed row have the same colour.
`r` bounds the distance to the starting row, not the entire configuration. -/
theorem same_colour (ht : T.Finite) (hf : (exits F.X U T).ncard < 6)
    (hm : F.Mixed U b a) (hrow : ∀ i, F.pt b a i ∈ disk F.X x r)
    (hroom : disk F.X x (r+3*n) ⊆ T) (i j : Fin n)
    (hi : ¬ F.Mixed U (!b) (a + F.offset b i))
    (hj : ¬ F.Mixed U (!b) (a + F.offset b j)) :
    F.pt b a i ∈ U ↔ F.pt b a j ∈ U := by
  have hbusy : F.Busy U T (b,a) := ⟨hm,fun k => hroom (enlarge (by omega) (hrow k))⟩
  obtain ⟨q,hq⟩ : ∃ q : Bool × A, ∀ p, p ≠ (b,a) → F.Busy U T p → p = q := by
    by_cases he : ∃ q, q ≠ (b,a) ∧ F.Busy U T q
    · obtain ⟨q,hne,hb⟩ := he
      exact ⟨q,fun _ hp h => F.busy_bound ht hf hbusy h hb hp hne⟩
    · exact ⟨(b,a),fun p hp h => (he ⟨p,hp,h⟩).elim⟩
  obtain ⟨k,hki,hkj,h₁,h₂,h₃⟩ := F.bypass b a i j q
  let c (l : Fin n) := a + F.offset b l - F.offset b k
  have join (l : Fin n) : F.pt b (c l) k = F.pt (!b) (a + F.offset b l) k := by
    rw [← F.switch b (c l) k,show c l + F.offset b k = a + F.offset b l from sub_add_cancel _ _]
  have near (l v : Fin n) : F.pt b (c l) v ∈ disk F.X x (r+n+n) := by
    have h := F.row_near (hrow l) (F.cross _ _ _) k
    rw [← join l] at h
    exact F.row_near h (F.row_pt _ _ _) v
  have mon (l : Fin n) (hl : k ≠ l) (h : (b,c l) ≠ q) : ¬ F.Mixed U b (c l) := by
    intro he
    apply h (hq _ ?_ ⟨he,fun v => hroom (enlarge (by omega) (near l v))⟩)
    intro hcl
    have heq : a + F.offset b l - F.offset b k = a := congrArg Prod.snd hcl
    rw [sub_eq_iff_eq_add] at heq
    exact hl (F.offset_inj b (add_left_cancel heq).symm)
  have mn : ¬ F.Mixed U (!b) (c i + F.offset b j) := by
    intro he
    apply h₃ (hq _ ?_ ⟨he,fun v => hroom (enlarge (by omega)
      (F.row_near (near i j) (F.cross _ _ _) v))⟩)
    exact fun e => Bool.not_ne_self _ (congrArg Prod.fst e)
  have mid : F.pt b (c i) j ∈ U ↔ F.pt b (c j) i ∈ U := by
    have he := F.mono_row mn j i
    rw [F.switch,show c i + F.offset b j = c j + F.offset b i by unfold c; abel,F.switch] at he
    exact he
  have endpt (l : Fin n) (hl : ¬ F.Mixed U (!b) (a + F.offset b l)) :
      F.pt b a l ∈ U ↔ F.pt b (c l) k ∈ U := by
    rw [join,← F.switch b a l]
    exact F.mono_row hl l k
  exact (endpt i hi).trans ((F.mono_row (mon i hki h₁) k j).trans
    (mid.trans ((F.mono_row (mon j hkj h₂) i k).trans (endpt j hj).symm)))

end OddFour.Frame
