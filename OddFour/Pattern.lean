module

public import OddFour.Window

@[expose] public section

/-! Finite tables of local changes. A table row records all four source
bits even at a boundary vertex. A flip must be internal and must agree at
both occurrences of a source. -/
noncomputable section
open Complex Filter Set SimpleGraph Pentagon
open scoped Classical
namespace OddFour
open Copies
variable {n M R : ℕ} {E : Set ℂ} {z : ℂ}

abbrev Bits (α : Type) := α → Fin 4 → Prop

def total {α : Type} (u : Bits α) (x : α) := (Finset.univ.filter (u x)).card

theorem Rule.lookup {α : Type} [Finite α] {f : ℂ → α → Prop}
    (h : ∀ i, Rule (fun z => f z i)) (q : (α → Prop) → Prop) : Rule (fun z => q (f z)) := by
  have hr (a : α → Prop) : Rule (fun z => f z = a) := by
    apply (Rule.every fun i => (h i).iff (.const (a i))).congr
    exact fun z => by simp only [funext_iff,propext_iff]
  exact (Rule.some_index fun a => (hr a).both (Rule.const (q a))).congr fun z => by simp

namespace Parameters
variable (P : Parameters n M)

def input (R : ℕ) (E : Set ℂ) (z : ℂ) : Bits (P.Node R) := fun x i => act (P.src x i) z ∈ E

theorem input_rule (h : Rule (· ∈ E)) (q : Bits (P.Node R) → Prop) :
    Rule (fun z => q (P.input R E z)) := by
  let f (z : ℂ) (a : P.Node R × Fin 4) := P.input R E z a.1 a.2
  exact Rule.lookup (f := f) (fun a => h.comp (act_flat (P.src_mem _ _))) (fun b => q (Function.curry b))

theorem input_iff (x : P.Node R) (i : Fin 4) : P.input R E z x i ↔
    (P.selected (planar E) (complexToPlane z)).Adj x.val (P.neighbor x.val i) := by
  rw [P.selected_iff,← P.plane_src,planar_iff]; rfl

theorem input_total (x : P.Node R) : total (P.input R E z) x = degree n M E (P.point x z) := by
  rw [degree,P.plane_point,preimageCount,total]
  congr 1
  apply Finset.filter_congr; intro i _
  rw [← P.plane_src,planar_iff]; rfl

theorem graph_total (H : SimpleGraph (Coord n)) (h : H ≤ P.frame.X) (x : Coord n) :
    (Finset.univ.filter (fun i => H.Adj x (P.neighbor x i))).card = (H.neighborSet x).ncard := by
  let s := Finset.univ.filter (fun i => H.Adj x (P.neighbor x i))
  have he : H.neighborSet x = P.neighbor x '' (s : Set (Fin 4)) := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,rfl⟩ := P.neighbor_surj (h hy)
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact (Finset.mem_filter.mp hi).2
  rw [he,ncard_image_of_injective _ (P.neighbor_inj x),ncard_coe_finset]

structure Change (u v : Bits (P.Node R)) : Prop where
  center : total v (P.rootNode R) = 1
  lower : ∀ x, ∃ k : ℕ, total u x = total v x + 2*k
  internal : ∀ x i, ¬ (u x i ↔ v x i) → P.neighbor x.val i ∈ disk P.frame.X P.origin R
  coherent : ∀ x i (y : P.Node R), y.val = P.neighbor x.val i → (v x i ↔ v y (reverse i))

def table (u : Bits (P.Node R)) : Bits (P.Node R) :=
  if h : ∃ v, P.Change u v then h.choose else u

theorem change_of_graph {H : SimpleGraph (Coord n)}
    (h : Lowers P.frame.X (P.selected (planar E) (complexToPlane z)) H P.origin R) :
    P.Change (P.input R E z) (P.table (P.input R E z)) := by
  suffices hex : ∃ v, P.Change (P.input R E z) v by
    rw [table,dite_eq_left hex]; exact hex.choose_spec
  let v : Bits (P.Node R) := fun x i => H.Adj x.val (P.neighbor x.val i)
  have ht (x : P.Node R) : total v x = (H.neighborSet x.val).ncard := P.graph_total _ h.1 _
  refine ⟨v,ht _ |>.trans h.2.1,?_,?_,?_⟩
  · intro x
    rw [ht,P.input_total,degree,P.plane_point,← P.degree_eq_count]
    exact h.2.2.1 _
  · intro x i hf
    by_contra hn
    apply hf
    rw [P.input_iff]
    exact (h.2.2.2 _ _ (fun he => hn he.2)).symm
  · intro x i y he
    simp only [v,he,P.back_neighbor]
    exact H.adj_comm _ _

/-- The only graph-theoretic hypothesis of the planar stage. -/
def Reducible (R : ℕ) := ∀ (E : Set ℂ) (z : ℂ), degree n M E z = 3 →
  (∀ x : P.Node R, 0 < degree n M E (P.point x z)) → P.Change (P.input R E z) (P.table (P.input R E z))

end Parameters

theorem uniform_table (ho : Odd n) : ∃ R : ℕ, ∀ M (P : Parameters n M), P.Reducible R := by
  obtain ⟨R,_,h⟩ := Parameters.uniform_lower (n := n) ho
  refine ⟨R,fun M P E z hz hall => ?_⟩
  obtain ⟨H,hH⟩ := h M P (planar E) (complexToPlane z) hz (fun x hx => by
    simpa only [degree,P.plane_point] using hall ⟨x,hx⟩)
  exact P.change_of_graph hH
end OddFour
