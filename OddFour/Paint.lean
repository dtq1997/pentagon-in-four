module

public import OddFour.Period
public import OddFour.Pattern

@[expose] public section

/-! Separate centres just when their lists of incident sources intersect.
Every change at an interior edge is then well defined, regardless of which
of its two darts is used to read the table. -/
noncomputable section
open Complex Set Filter Pentagon
open scoped Classical
namespace OddFour.Parameters
variable {n M R : ℕ} (P : Parameters n M) {E : Set ℂ} {p : ℂ → Prop} {c z : ℂ}

def Apart (R : ℕ) (p : ℂ → Prop) := ∀ c ∈ body n, p c → ∀ d, p d →
  ∀ (x y : P.Node R) (i j : Fin 4), act (P.src x i) c = act (P.src y j) d → c = d

theorem palette (R : ℕ) : ∃ s : Finset (ℂ → Prop), (∀ z, ∃ p ∈ s, p z) ∧
    ∀ p ∈ s, Rule p ∧ P.Apart R p := by
  let A := P.Node R × Fin 4
  let f (a : A) := P.src a.1 a.2
  obtain ⟨s,hs,hc,h⟩ := P.colours (fun a : A × A => (f a.2)⁻¹ * f a.1)
    (fun _ => Subgroup.mul_mem _ (Subgroup.inv_mem _ (P.src_mem _ _)) (P.src_mem _ _))
  refine ⟨s,hc,fun p hp => ⟨hs p hp,?_⟩⟩
  intro c hc hpc d hpd x y i j he
  have e : act ((P.src y j)⁻¹ * P.src x i) c = d := by rw [act_mul,he,act_inv]
  exact (h p hp c hc hpc ((x,i),(y,j)) (e.symm ▸ hpd)).symm.trans e

def Active (n M : ℕ) (p : ℂ → Prop) (E : Set ℂ) (c : ℂ) := p c ∧ degree n M E c = 3

def diff (R : ℕ) (E : Set ℂ) (c : ℂ) (x : P.Node R) (i : Fin 4) :=
  ¬(P.input R E c x i ↔ P.table (P.input R E c) x i)

def flips (R : ℕ) (p : ℂ → Prop) (E : Set ℂ) : Set ℂ := {z | ∃ (x : P.Node R) (i : Fin 4),
  let c := act (P.src x i)⁻¹ z
  Active n M p E c ∧ P.diff R E c x i}

def paint (R : ℕ) (p : ℂ → Prop) (E : Set ℂ) := toggle E (P.flips R p E)

theorem paint_rule (R : ℕ) (hp : Rule p) (hr : Rule (· ∈ E)) : Rule (· ∈ P.paint R p E) := by
  have ha : Rule (Active n M p E) := hp.both ((P.input_rule hr (fun u => total u (P.rootNode R) = 3)).congr
    (q := fun z => degree n M E z = 3) fun z => by rw [P.input_total,P.point_root])
  apply hr.toggle
  unfold flips
  simp only [mem_ofPred_eq]
  apply Rule.some_index; intro x
  apply Rule.some_index; intro i
  exact (ha.both (P.input_rule hr (fun u => ¬(u x i ↔ P.table u x i)))).comp
    (act_flat (Subgroup.inv_mem _ (P.src_mem x i)))

theorem flip_iff : z ∈ P.flips R p E ↔ ∃ c, Active n M p E c ∧ ∃ (x : P.Node R) (i : Fin 4),
    P.diff R E c x i ∧ act (P.src x i) c = z := by
  constructor
  · rintro ⟨x,i,ha,hd⟩
    exact ⟨_,ha,x,i,hd,act_inv' _ _⟩
  · rintro ⟨c,ha,x,i,hd,rfl⟩
    exact ⟨x,i,by simpa only [act_inv] using And.intro ha hd⟩

theorem paint_input (hp : P.Apart R p) (ha : Active n M p E c) (hc : c ∈ body n)
    (hf : FreeAt n M c) (ht : P.Change (P.input R E c) (P.table (P.input R E c))) :
    P.input R (P.paint R p E) c = P.table (P.input R E c) := by
  funext x i
  have he : act (P.src x i) c ∈ P.flips R p E ↔ P.diff R E c x i := by
    rw [P.flip_iff]
    refine ⟨?_,fun h => ⟨_,ha,x,i,h,rfl⟩⟩
    rintro ⟨d,hd,y,j,hj,e⟩
    obtain rfl := hp c hc ha.1 d hd.1 x y i j e.symm
    have hs := congrArg complexToPlane e.symm
    rw [P.plane_src,P.plane_src] at hs
    have hu : P.input R E c x i ↔ P.input R E c y j := by simp only [input,e]
    have hv : P.table (P.input R E c) x i ↔ P.table (P.input R E c) y j := by
      rcases (P.source_equal hf (P.accessible x.property) (P.accessible y.property) i j).mp hs with
        ⟨hx,rfl⟩ | ⟨hy,rfl⟩
      · rw [Subtype.ext hx]
      exact ht.coherent _ _ _ hy
    exact fun h => hj (hu.symm.trans (h.trans hv))
  apply propext
  change (¬(P.input R E c x i ↔ act (P.src x i) c ∈ P.flips R p E)) ↔ _
  rw [he,diff]; tauto
end OddFour.Parameters
