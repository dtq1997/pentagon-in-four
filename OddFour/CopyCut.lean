module

public import Mathlib.Combinatorics.SimpleGraph.Tutte

@[expose] public section

/-! `finite.md`, lines 188–206. Counting components against a fixed matching.
We keep the original mates, including the mates of the two removed copies.
The inclusion `j` forgets the two successive vertex deletions. -/

open Set SimpleGraph Function
namespace OddFour.Copies

variable {D R : Type*}

/-- A fixed-point-free involution is itself a perfect matching. -/
theorem even_of_pairs [Finite D] {p : D → D} (hp : Involutive p) (hne : ∀ d, p d ≠ d) :
    Even (Nat.card D) := by
  let H : SimpleGraph D := {
    Adj := fun a b => p a = b
    symm := ⟨fun a b h => h ▸ hp a⟩
    loopless := ⟨hne⟩ }
  have h : (⊤ : H.Subgraph).IsPerfectMatching := by
    rw [Subgraph.isPerfectMatching_iff]
    exact fun a => ⟨p a, rfl, fun _ h => Eq.symm h⟩
  let := Fintype.ofFinite D
  rw [Nat.card_eq_fintype_card]
  exact h.even_card

/-- A subset of copies closed under taking mates has even size. -/
theorem even_of_closed [Finite D] {p : D → D} (hp : Involutive p) (hne : ∀ d, p d ≠ d)
    {s : Set D} (hs : MapsTo p s s) : Even s.ncard := by
  rw [← Nat.card_coe_set_eq]
  exact even_of_pairs (p := fun d : s => ⟨p d, hs d.2⟩)
    (fun d => Subtype.ext (hp d)) (fun d h => hne d (congrArg Subtype.val h))

variable [Finite D] [Finite R] {p : D → D} {j : R → D} {Z : SimpleGraph R}

/-- Every odd component uses a distinct deleted copy. If there are at least
as many odd components as deletions, this use is bijective. -/
theorem tight (hp : Involutive p) (hne : ∀ d, p d ≠ d) (hj : Injective j)
    (hedge : ∀ a b, p (j a) = j b → Z.Adj a b)
    (hcount : Nat.card D ≤ Nat.card R + Z.oddComponents.ncard) :
    ∃ f : ↑((range j)ᶜ) ≃ Z.oddComponents, ∀ d : ↑((range j)ᶜ), ∃ a : R,
      j a = p d ∧ a ∈ (f d).val.supp := by
  classical
  have exits (c : Z.oddComponents) : ∃ d : ↑((range j)ᶜ), ∃ a : R,
      j a = p d ∧ a ∈ c.val.supp := by
    by_contra h
    have hc : MapsTo p (j '' c.val.supp) (j '' c.val.supp) := by
      rintro _ ⟨a,ha,rfl⟩
      by_cases hb : p (j a) ∈ range j
      · obtain ⟨b,hb⟩ := hb
        exact ⟨b, (c.val.mem_supp_congr_adj (hedge a b hb.symm)).mp ha, hb⟩
      exact (h ⟨⟨_,hb⟩,a,(hp _).symm,ha⟩).elim
    have hh := even_of_closed hp hne hc
    rw [ncard_image_of_injective _ hj] at hh
    exact Nat.not_even_iff_odd.mpr c.prop hh
  choose g a ha hc using exits
  have hg : Injective g := by
    intro c c' e
    have he : a c = a c' := hj (by rw [ha,ha,e])
    exact Subtype.ext (ConnectedComponent.eq_of_common_vertex (hc c) (he.symm ▸ hc c'))
  have he : Nat.card Z.oddComponents = Nat.card (↑((range j)ᶜ) : Type _) := by
    apply le_antisymm (Nat.card_le_card_of_injective _ hg)
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    have hh := ncard_compl_add_ncard (range j)
    rw [ncard_range_of_injective hj] at hh
    omega
  let e := Equiv.ofBijective g ((Nat.bijective_iff_injective_and_card _).mpr ⟨hg,he⟩)
  refine ⟨e.symm, fun d => ⟨a (e.symm d), ?_, hc _⟩⟩
  rw [ha, show g (e.symm d) = d from e.apply_symm_apply d]

/-- Tutte's strict inequality is a gap of at least two, since the order
before the two deletions was even. -/
theorem cut_count {A : Set D} (hA : A.ncard = 2) (he : Even (Nat.card D))
    {Y : SimpleGraph (↑(Aᶜ) : Type _)} {B : Set (↑(Aᶜ) : Type _)} (hB : Y.IsTutteViolator B) :
    Nat.card D ≤ Nat.card ((⊤ : Y.Subgraph).deleteVerts B).verts +
      ((⊤ : Y.Subgraph).deleteVerts B).coe.oddComponents.ncard := by
  let Z := ((⊤ : Y.Subgraph).deleteVerts B).coe
  have hpar := odd_ncard_oddComponents Z
  rw [Nat.odd_iff, Nat.odd_iff] at hpar
  have h₁ := ncard_compl_add_ncard A
  have h₂ := ncard_compl_add_ncard B
  rw [Nat.card_coe_set_eq] at h₂
  have h₃ : Nat.card ((⊤ : Y.Subgraph).deleteVerts B).verts = Bᶜ.ncard := by
    rw [Nat.card_coe_set_eq, Subgraph.deleteVerts_verts, Subgraph.verts_top, compl_eq_univ_sdiff B]
  rw [Nat.even_iff] at he
  unfold IsTutteViolator at hB
  unfold Z at hpar
  rw [h₃] at hpar ⊢
  by_cases hb : Bᶜ.ncard % 2 = 1
  · have := hpar.mpr hb
    omega
  · have := mt hpar.mp hb
    omega

end OddFour.Copies
