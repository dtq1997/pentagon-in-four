module

public import OddFour.Reduction
public import Mathlib.Basic.Finite.Sigma

@[expose] public section

/-! `finite.md`, lines 209–231. Count edges at their outside end.
Only the outside endpoint of a counted edge has to be in the larger ball. -/
open Set SimpleGraph Function
namespace OddFour.Copies
variable {V I : Type*} {X E : SimpleGraph V} {A : Set E.Dart}

/-- Edges directed out of `U`, whose outside endpoint belongs to `T`. -/
def exits (X : SimpleGraph V) (U T : Set V) : Set (V × V) :=
  {e | e.1 ∈ U ∧ X.Adj e.1 e.2 ∧ e.2 ∉ U ∧ e.2 ∈ T}

/-- The independent set estimate, to be supplied by the first family of cycles. -/
def Gain (X : SimpleGraph V) (m : ℕ) : Prop :=
  ∀ S T : Set V, S.Finite → T.Finite → (∀ x ∈ S, ∀ y ∈ S, ¬ X.Adj x y) →
    (∀ x ∈ S, X.neighborSet x ⊆ T) → (m+1)*S.ncard ≤ m*T.ncard

/-- The local cut estimate is needed only for an edge whose two ends have
neighbours on their respective sides. -/
def Six (X : SimpleGraph V) (S T : Set V) : Prop :=
  ∀ U : Set V, ∀ x ∈ S, ∀ y ∈ S, x ∈ U → y ∉ U → X.Adj x y →
    (∃ z ∈ U, X.Adj x z) → (∃ z ∉ U, X.Adj y z) → 6 ≤ (exits X U T).ncard

/-- A ball is connected: a property propagating along all its edges is
constant there once it holds at one vertex. -/
def Spreads (X : SimpleGraph V) (S : Set V) : Prop :=
  ∀ P : V → Prop, (∀ x ∈ S, ∀ y ∈ S, X.Adj x y → P x → P y) →
    ∀ x ∈ S, P x → ∀ y ∈ S, P y

/-- The sum of the numbers of exits is bounded by the four incoming slots
per vertex. Distinct regions cannot use the same ordered pair. -/
theorem capacity [Fintype I] (U : I → Set V) (hd : Pairwise fun i j => Disjoint (U i) (U j))
    {T : Set V} (ht : T.Finite) (hfour : ∀ v, (X.neighborSet v).ncard = 4) :
    ∑ i, (exits X (U i) T).ncard ≤ 4*T.ncard := by
  classical
  let _ := ht.fintype
  have fn (x : V) : (X.neighborSet x).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [hfour]; decide)
  let _ (v : T) : Finite (X.neighborSet v) := (fn v).to_subtype
  let f (e : Σ i, exits X (U i) T) : Σ y : T, X.neighborSet y :=
    ⟨⟨e.2.val.2,e.2.prop.2.2.2⟩,⟨e.2.val.1,e.2.prop.2.1.symm⟩⟩
  have hf : Injective f := by
    rintro ⟨i,⟨⟨a,b⟩,hab⟩⟩ ⟨j,⟨⟨c,d⟩,hcd⟩⟩ he
    have e₁ : a = c := congrArg (fun e => e.2.val) he
    have e₂ : b = d := congrArg (fun e => e.1.val) he
    subst c d
    have : i = j := by
      by_contra h
      exact Set.disjoint_left.mp (hd h) hab.1 hcd.1
    subst j
    rfl
  let _ : Finite (Σ i, exits X (U i) T) := Finite.of_injective _ hf
  let _ (i : I) : Finite (exits X (U i) T) :=
    Finite.of_injective (Sigma.mk (β := fun j => ↥(exits X (U j) T)) i) (by simp [Injective])
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sigma,Nat.card_sigma] at h
  simpa [Nat.card_coe_set_eq,hfour,Nat.mul_comm,← Nat.card_eq_fintype_card] using h

namespace Barrier
variable (B : Barrier X A)

def vacant : Set V := {y | ∀ a : E.Dart, a.fst = y → a ∈ B.cut}

theorem not_vacant (d : B.cut) : d.val.snd ∉ B.vacant :=
  fun h => B.live d (h d.val.symm rfl)

theorem no_cross {d e : B.cut} (h : d ≠ e) {x : V} (hx : x ∈ B.region d) :
    ¬ X.Adj x e.val.snd :=
  B.separated d e h _ hx _ (B.start e)

theorem restrict_exits (d : B.cut) (T : Set V) :
    exits X (B.region d) (T ∩ B.vacant) = exits X (B.region d) T := by
  ext e
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩,fun h =>
    ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,B.boundary d _ _ h.1 h.2.1 h.2.2.1⟩⟩

variable {S T : Set V}

/-- Propagate from another projection until the last exit from this one.
This formulation avoids making a choice of a shortest path. -/
theorem six_exits (hfour : ∀ v, (X.neighborSet v).ncard = 4)
    (hs : Spreads X S) (h6 : Six X S T) {d e : B.cut} (hne : d ≠ e)
    (hd : d.val.snd ∈ S) (he : e.val.snd ∈ S) (hn : (B.region d).Nontrivial) :
    6 ≤ (exits X (B.region d) T).ncard := by
  by_contra h
  let P (y : V) := y ∉ B.region d ∧ ∃ z ∉ B.region d, X.Adj y z
  have step : ∀ y ∈ S, ∀ x ∈ S, X.Adj y x → P y → P x := by
    intro y hy x hx hxy hp
    refine ⟨fun hi => h (h6 _ x hx y hy hi hp.1 hxy.symm (B.linked d hn x hi) hp.2),
      y,hp.1,hxy.symm⟩
  have hp : P e.val.snd := by
    obtain ⟨z,hz⟩ := Set.nonempty_of_ncard_ne_zero (s := X.neighborSet e.val.snd)
      (by rw [hfour]; decide)
    exact ⟨fun hh => Set.disjoint_left.mp (B.apart _ _ hne) hh (B.start e),
      z,fun hh => B.no_cross hne hh (X.mem_neighborSet _ _ |>.mp hz).symm,hz⟩
  exact (hs P step _ he hp _ hd).1 (B.start d)

theorem four_exits (hfour : ∀ v, (X.neighborSet v).ncard = 4)
    (d : B.cut) (hd : X.neighborSet d.val.snd ⊆ T) (h : (B.region d).Subsingleton) :
    4 ≤ (exits X (B.region d) T).ncard := by
  have eq : exits X (B.region d) T = Prod.mk d.val.snd '' X.neighborSet d.val.snd := by
    ext ⟨x,y⟩
    constructor
    · intro he
      have heq : x = d.val.snd := h he.1 (B.start d)
      subst x
      exact ⟨y,he.2.1,rfl⟩
    · rintro ⟨z,hz,hh⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
      exact ⟨B.start d,hz,fun hy => (X.mem_neighborSet _ _ |>.mp hz).ne (h (B.start d) hy),hd hz⟩
  rw [eq,ncard_image_of_injective _ (fun _ _ he => (Prod.mk.inj he).2),hfour]

end Barrier
end OddFour.Copies
