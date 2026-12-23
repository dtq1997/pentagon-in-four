module

public import OddFour.Projection

@[expose] public section

/-! `finite.md`, lines 188–211. There is one copy for each dart of the
selected graph `E`. Its base is `fst`, its mate is the reverse dart.
No copy is required at a boundary vertex. -/

open Set SimpleGraph Function
namespace OddFour.Copies
variable {V : Type*} {X E : SimpleGraph V}

/-- Only the first two copies `A` are removed before applying Tutte. -/
def graph (X : SimpleGraph V) {E : SimpleGraph V} (A : Set E.Dart) :
    SimpleGraph (↑(Aᶜ) : Type _) where
  Adj a b := a ≠ b ∧ (a.val.fst = b.val.fst ∨ X.Adj a.val.fst b.val.fst)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.imp Eq.symm Adj.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The data used in both expansion estimates. `cut` includes the first two
copies. Each deleted dart labels its own projected odd component. -/
structure Barrier (X : SimpleGraph V) {E : SimpleGraph V} (A : Set E.Dart) where
  cut : Set E.Dart
  contains : A ⊆ cut
  live : ∀ d : cut, d.val.symm ∉ cut
  region : cut → Set V
  start : ∀ d : cut, d.val.snd ∈ region d
  apart : ∀ d e, d ≠ e → Disjoint (region d) (region e)
  separated : ∀ d e, d ≠ e → ∀ x ∈ region d, ∀ y ∈ region e, ¬ X.Adj x y
  linked : ∀ d, (region d).Nontrivial → ∀ x ∈ region d, ∃ y ∈ region d, X.Adj x y
  boundary : ∀ d x y, x ∈ region d → X.Adj x y → y ∉ region d →
    ∀ a : E.Dart, a.fst = y → a ∈ cut

variable {A : Set E.Dart} [Finite E.Dart]

/-- If the graph with the two copies removed has no perfect matching, the
mates of *all* deleted copies lie in pairwise distinct odd components. -/
theorem barrier_of_failure (hEX : E ≤ X) (hA : A.ncard = 2)
    (h : ¬ ∃ M : (graph X A).Subgraph, M.IsPerfectMatching) : Nonempty (Barrier X A) := by
  classical
  rw [tutte] at h
  push Not at h
  obtain ⟨B,hB⟩ := h
  let K := (⊤ : (graph X A).Subgraph).deleteVerts B
  let j : K.verts → E.Dart := fun a => a.val.val
  have hj : Injective j := fun _ _ e => Subtype.ext (Subtype.ext e)
  have adj (a b : K.verts) (hne : a ≠ b)
      (hh : (j a).fst = (j b).fst ∨ X.Adj (j a).fst (j b).fst) : K.coe.Adj a b := by
    exact ⟨a.prop,b.prop,show (graph X A).Adj a.val b.val from
      ⟨fun e => hne (Subtype.ext e),hh⟩⟩
  have mates (a b : K.verts) (he : (j a).symm = j b) : K.coe.Adj a b := by
    apply adj a b (by rintro rfl; exact (j a).symm_ne he)
    rw [← he]
    exact Or.inr (hEX (j a).adj)
  obtain ⟨f,hf⟩ := tight Dart.symm_involutive Dart.symm_ne hj mates
    (cut_count hA (even_of_pairs Dart.symm_involutive Dart.symm_ne) hB)
  let π : K.verts → V := fun a => (j a).fst
  have same {a b : K.verts} (hh : π a = π b ∨ X.Adj (π a) (π b)) :
      K.coe.connectedComponentMk a = K.coe.connectedComponentMk b := by
    by_cases he : a = b
    · rw [he]
    exact ConnectedComponent.eq.mpr (adj a b he hh).reachable
  refine ⟨⟨(range j)ᶜ,?_,?_,fun d => π '' (f d).val.supp,?_,?_,?_,?_,?_⟩⟩
  · rintro _ ha ⟨a,rfl⟩
    exact a.val.prop ha
  · intro d hd
    obtain ⟨a,ha,_⟩ := hf d
    exact hd ⟨a,ha⟩
  · intro d
    obtain ⟨a,ha,hc⟩ := hf d
    exact ⟨a,hc,congrArg (fun u : E.Dart => u.fst) ha⟩
  · intro d e hne
    apply Set.disjoint_left.mpr
    rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,he⟩
    exact hne (f.injective (Subtype.ext ((ConnectedComponent.mem_supp_iff _ _ |>.mp ha).symm.trans
      ((same (.inl he.symm)).trans (ConnectedComponent.mem_supp_iff _ _ |>.mp hb)))))
  · rintro d e hne _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ he
    exact hne (f.injective (Subtype.ext ((ConnectedComponent.mem_supp_iff _ _ |>.mp ha).symm.trans
      ((same (.inr he)).trans (ConnectedComponent.mem_supp_iff _ _ |>.mp hb)))))
  · rintro d hn _ ⟨a,ha,rfl⟩
    by_contra h
    have constant (b : K.verts) (hb : b ∈ (f d).val.supp) : π b = π a := by
      have path := ConnectedComponent.eq.mp (ConnectedComponent.eq_of_common_vertex
        (show a ∈ (K.coe.connectedComponentMk a).supp from rfl) ha |>.trans
        (ConnectedComponent.mem_supp_iff _ _ |>.mp hb).symm)
      rw [reachable_iff_reflTransGen] at path
      clear hb
      induction path with
      | refl => rfl
      | @tail u v hu huv ih =>
        have hv : v ∈ (f d).val.supp := by
          rw [ConnectedComponent.mem_supp_iff]
          exact (ConnectedComponent.eq.mpr ((reachable_iff_reflTransGen _ _).mpr
            (hu.tail huv))).symm.trans ha
        have edge : π u = π v ∨ X.Adj (π u) (π v) := huv.2.2.2
        rcases edge with e | he
        · exact e.symm.trans ih
        · rw [ih] at he
          exact (h ⟨π v,⟨v,hv,rfl⟩,he⟩).elim
    obtain ⟨_,⟨b,hb,rfl⟩,_,⟨c,hc,rfl⟩,hbc⟩ := hn
    exact hbc ((constant b hb).trans (constant c hc).symm)
  · rintro d _ y ⟨a,ha,rfl⟩ hxy hy _ he ⟨b,rfl⟩
    apply hy
    refine ⟨b,?_,he⟩
    rw [ConnectedComponent.mem_supp_iff, same (a := b) (b := a) (.inr ?_)]
    · exact ha
    · change (j b).fst = y at he
      change X.Adj (j b).fst (π a)
      rw [he]
      exact hxy.symm

/-- The positive alternative, with multiplicities counted *after* deletion. -/
theorem project_graph (h : ∃ M : (graph X A).Subgraph, M.IsPerfectMatching) :
    ∃ F : SimpleGraph V, F ≤ X ∧ F.support ⊆ E.support ∧
      ∀ x, ∃ k : ℕ, {d : ↑(Aᶜ) | d.val.fst = x}.ncard = (F.neighborSet x).ncard + 2*k := by
  classical
  obtain ⟨M,hM⟩ := h
  choose p hp _ using Subgraph.isPerfectMatching_iff.mp hM
  have hi : Involutive p := fun a => hM.1.eq_of_adj_left (hp _) (hp a).symm
  obtain ⟨F,hF,hs,hk⟩ := project X (fun d : ↑(Aᶜ) => d.val.fst) hi
    (fun d => ((hp d).adj_sub.ne).symm) (fun d => (hp d).adj_sub.2)
  refine ⟨F,hF,hs.trans ?_,hk⟩
  rintro _ ⟨d,rfl⟩
  exact ⟨_,d.val.adj⟩

end OddFour.Copies
