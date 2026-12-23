module

public import OddFour.Chain
public import OddFour.Size
public import OddFour.Gain

@[expose] public section

/-! `finite.md`, lines 180–186. With fewer than six exits, the intersection
of two mixed rows would have no neighbour of its own colour. -/
open SimpleGraph Set
namespace OddFour.Frame
open Copies
variable {A : Type*} [AddCommGroup A] {n m : ℕ} (F : Frame A n)
variable {U T : Set (A × Fin n)} {b : Bool} {a : A} {x y z : A × Fin n} {r : ℕ}

theorem mixed_of_edge (hxy : F.row b x = F.row b y) (hx : x ∈ U) (hy : y ∉ U) :
    F.Mixed U b (F.row b x) := by
  refine ⟨x.2,y.2,by rw [pt_row];exact hx,?_⟩
  rw [hxy,pt_row]
  exact hy

theorem mono_at (ht : T.Finite) (hf : (exits F.X U T).ncard < 6)
    (hx : x ∈ disk F.X z r) (hroom : disk F.X z (r+4*n) ⊆ T)
    (hm : F.Mixed U b (F.row b x)) (hm' : F.Mixed U (!b) (F.row (!b) x))
    {i : Fin n} (hi : i ≠ x.2) : ¬ F.Mixed U (!b) (F.row b x + F.offset b i) := by
  have busy (c : Bool) (hc : F.Mixed U c (F.row c x)) : F.Busy U T (c,F.row c x) :=
    ⟨hc,fun j => hroom (enlarge (by omega) (F.row_near hx rfl j))⟩
  intro h
  have hbi : F.Busy U T (!b,F.row b x + F.offset b i) :=
    ⟨h,fun j => hroom (enlarge (by omega)
      (F.row_near (F.row_near hx rfl i) (F.cross b _ _) j))⟩
  have he := F.busy_bound ht hf (busy b hm) hbi (busy (!b) hm')
    (fun e => Bool.not_ne_self _ (congrArg Prod.fst e))
    (fun e => Bool.not_ne_self _ (congrArg Prod.fst e))
  have h₁ : F.row b x + F.offset b i = F.row (!b) x := congrArg Prod.snd he
  have h₂ := F.cross b (F.row b x) x.2
  rw [pt_row] at h₂
  exact hi (F.offset_inj b (add_left_cancel (h₁.trans h₂)))

theorem isolated_row (ht : T.Finite) (hf : (exits F.X U T).ncard < 6)
    (hx : x ∈ disk F.X z r) (hroom : disk F.X z (r+4*n) ⊆ T)
    (hm : F.Mixed U b (F.row b x)) (hm' : F.Mixed U (!b) (F.row (!b) x))
    (hy : F.row b x = F.row b y) (hne : x ≠ y) : ¬ (x ∈ U ↔ y ∈ U) := by
  intro he
  have hidx : y.2 ≠ x.2 := by
    intro h
    exact hne ((F.pt_row b x).symm.trans (by rw [hy,← h,F.pt_row]))
  have hc (i : Fin n) : F.pt b (F.row b x) i ∈ U ↔ y ∈ U := by
    by_cases hi : i = x.2
    · rw [hi,pt_row]; exact he
    have h := F.same_colour ht hf hm (F.row_near (b := b) hx rfl)
      (fun _ hy => hroom (enlarge (by omega) hy)) i y.2
      (F.mono_at ht hf hx hroom hm hm' hi) (F.mono_at ht hf hx hroom hm hm' hidx)
    rw [← show F.pt b (F.row b x) y.2 = y by rw [hy,pt_row]]
    exact h
  obtain ⟨i,j,hi,hj⟩ := hm
  exact hj ((hc j).mpr ((hc i).mp hi))

theorem isolated (ht : T.Finite) (hf : (exits F.X U T).ncard < 6)
    (hx : x ∈ disk F.X z r) (hroom : disk F.X z (r+4*n) ⊆ T)
    (hm : F.Mixed U b (F.row b x)) (hm' : F.Mixed U (!b) (F.row (!b) x))
    (ha : F.X.Adj x y) : ¬ (x ∈ U ↔ y ∈ U) := by
  have hne := ha.ne
  obtain ⟨c,hc⟩ := ha.2
  by_cases he : c = b
  · subst c; exact F.isolated_row ht hf hx hroom hm hm' hc hne
  have he' : c = (!b) := by revert he; cases c <;> cases b <;> decide
  rw [he'] at hc
  exact F.isolated_row ht hf hx hroom hm' (by simpa using hm) hc hne

theorem six_in (z : A × Fin n) (t u : ℕ) (huu : t+4*n ≤ u) :
    Six F.X (disk F.X z t) (disk F.X z u) := by
  intro U x hx y hy hu hv hxy hxin hyout
  by_contra! hf
  have ht := (F.size z u).1
  have hroom : disk F.X z (t+4*n) ⊆ disk F.X z u := enlarge huu
  obtain ⟨b,hb⟩ := hxy.2
  have hm := F.mixed_of_edge hb hu hv
  have h₁ : ¬ F.Mixed U (!b) (F.row (!b) x) := by
    intro h
    obtain ⟨w,hw,ha⟩ := hxin
    exact F.isolated ht hf hx hroom hm h ha (iff_of_true hu hw)
  have h₂ : ¬ F.Mixed U (!b) (F.row (!b) y) := by
    intro h
    obtain ⟨w,hw,ha⟩ := hyout
    rw [hb] at hm
    exact F.isolated ht hf hy hroom hm h ha (iff_of_false hv hw)
  have cross_at (v : A × Fin n) : F.row b v + F.offset b v.2 = F.row (!b) v := by
    simpa only [pt_row] using (F.cross b (F.row b v) v.2).symm
  have he := F.same_colour ht hf hm (F.row_near (b := b) hx rfl)
    (fun _ h => hroom (enlarge (by omega) h)) x.2 y.2
    (by rw [cross_at]; exact h₁) (by rw [hb,cross_at]; exact h₂)
  rw [pt_row,hb,pt_row] at he
  exact hv (he.mp hu)

/-- The stated 10n estimate about either endpoint. -/
theorem six_near (x y : A × Fin n) (ha : F.X.Adj x y) (hx : x ∈ U) (hy : y ∉ U)
    (hi : ∃ w ∈ U, F.X.Adj x w) (ho : ∃ w ∉ U, F.X.Adj y w) :
    6 ≤ (exits F.X U (disk F.X x (10*n))).ncard ∧
    6 ≤ (exits F.X U (disk F.X y (10*n))).ncard := by
  have h : 1 + 4*n ≤ 10*n := by have := F.large; omega
  exact ⟨F.six_in x _ _ h U x center_mem y (step (t := 0) center_mem ha) hx hy ha hi ho,
    F.six_in y _ _ h U x (step (t := 0) center_mem ha.symm) y center_mem hx hy ha hi ho⟩

theorem six (z : A × Fin n) (t : ℕ) :
    Six F.X (disk F.X z (t+1)) (disk F.X z (t+12*n)) :=
  F.six_in _ _ _ (by have := F.large; omega)

theorem bounds (hn : n = 2*m+1) (x : A × Fin n) {j : ℕ} (hj : 0 < j)
    (hgap : (3*m+2)^j * (n*(2*(j*(12*n))+1)^n) < 2*(3*m+3)^j) :
    Bounds F.X x m j (fun i => i*(12*n)) := by
  refine ⟨?_,hj,F.four,F.gain hn,?_,(F.size x _).1,
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (F.size x _).2) hgap⟩
  · intro i _; rw [Nat.succ_mul i]; exact Nat.add_le_add_left (show 2 ≤ 12*n by have := F.large; omega) _
  · intro i _; rw [Nat.succ_mul i]; exact F.six x (i*(12*n))

/-- The finite-ball reduction lemma for the two families C and D. -/
theorem lower (ho : Odd n) :
    ∃ R : ℕ, 12*n < R ∧ ∀ (F : Frame A n) (x : A × Fin n) (E : SimpleGraph (A × Fin n)), E ≤ F.X →
      (E.neighborSet x).ncard = 3 → (∀ y ∈ disk F.X x R, 0 < (E.neighborSet y).ncard) →
      ∃ H : SimpleGraph (A × Fin n), Lowers F.X E H x R := by
  obtain ⟨m,hm⟩ := ho
  obtain ⟨j,hj,hgap⟩ := exists_forbidden_radius m n (12*n)
  refine ⟨j*(12*n)+1,Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ hj),?_⟩
  intro F x E hE hx hp
  exact (F.bounds hm x hj hgap).local_reduction hE hx fun y hy => hp y (enlarge (Nat.le_succ _) hy)

end OddFour.Frame
