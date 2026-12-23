module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-! Finite Boolean decisions by affine inequalities on the real plane. We use
unbundled coefficients for the two coordinates so a constant test is legal;
only nonconstant tests will supply lines to the generic-point criterion. -/
noncomputable section
open Complex Set
open scoped ComplexConjugate
namespace OddFour

def Form (f : ℂ → ℝ) := ∃ a b c : ℝ, ∀ z : ℂ, f z = a*z.re + b*z.im + c

def Flat (g : ℂ → ℂ) := Form (fun z => (g z).re) ∧ Form (fun z => (g z).im)

inductive Rule : (ℂ → Prop) → Prop
  | lt {f : ℂ → ℝ} (h : Form f) : Rule (fun z => 0 < f z)
  | neg {p : ℂ → Prop} (h : Rule p) : Rule (fun z => ¬p z)
  | both {p q : ℂ → Prop} (hp : Rule p) (hq : Rule q) : Rule (fun z => p z ∧ q z)

namespace Form
variable {f g : ℂ → ℝ} {u : ℂ → ℂ}

theorem re : Form Complex.re := ⟨1,0,0,fun z => by ring⟩
theorem im : Form Complex.im := ⟨0,1,0,fun z => by ring⟩
theorem const (a : ℝ) : Form (fun _ => a) := ⟨0,0,a,fun z => by ring⟩

theorem add (hf : Form f) (hg : Form g) : Form (fun z => f z + g z) := by
  obtain ⟨a,b,c,he⟩ := hf
  obtain ⟨d,e,l,he'⟩ := hg
  exact ⟨a+d,b+e,c+l,fun z => by simp only [he,he']; ring⟩

theorem sub (hf : Form f) (hg : Form g) : Form (fun z => f z - g z) := by
  obtain ⟨a,b,c,he⟩ := hf
  obtain ⟨d,e,l,he'⟩ := hg
  exact ⟨a-d,b-e,c-l,fun z => by simp only [he,he']; ring⟩

theorem scale (t : ℝ) (hf : Form f) : Form (fun z => t * f z) := by
  obtain ⟨a,b,c,he⟩ := hf
  exact ⟨t*a,t*b,t*c,fun z => by simp only [he]; ring⟩

theorem comp (hf : Form f) (hu : Flat u) : Form (fun z => f (u z)) := by
  obtain ⟨a,b,c,he⟩ := hf
  simp only [he]
  exact ((hu.1.scale a).add (hu.2.scale b)).add (.const _)
end Form

namespace Flat
variable {u v : ℂ → ℂ}
theorem id : Flat (fun z => z) := ⟨.re,.im⟩
theorem const (a : ℂ) : Flat (fun _ => a) := ⟨.const _,.const _⟩
theorem add (hu : Flat u) (hv : Flat v) : Flat (fun z => u z + v z) :=
  ⟨hu.1.add hv.1,hu.2.add hv.2⟩
theorem sub (hu : Flat u) (hv : Flat v) : Flat (fun z => u z - v z) :=
  ⟨hu.1.sub hv.1,hu.2.sub hv.2⟩
theorem mul (a : ℂ) (hu : Flat u) : Flat (fun z => a * u z) := by
  simp only [Flat, Complex.mul_re, Complex.mul_im]
  exact ⟨(hu.1.scale a.re).sub (hu.2.scale a.im),(hu.2.scale a.re).add (hu.1.scale a.im)⟩
theorem smul (a : ℝ) (hu : Flat u) : Flat (fun z => a • u z) := by
  simpa only [Complex.real_smul] using hu.mul (a : ℂ)
theorem star : Flat (fun z => conj z) := by
  refine ⟨.re,?_⟩
  simpa only [neg_one_mul,conj_im] using Form.im.scale (-1)
theorem comp (hu : Flat u) (hv : Flat v) : Flat (fun z => u (v z)) :=
  ⟨hu.1.comp hv,hu.2.comp hv⟩
end Flat

namespace Rule
variable {p q : ℂ → Prop} {u : ℂ → ℂ} {f g : ℂ → ℝ}

theorem congr (hp : Rule p) (h : ∀ z, p z ↔ q z) : Rule q := by
  rwa [← show p = q from funext fun z => propext (h z)]

theorem either (hp : Rule p) (hq : Rule q) : Rule (fun z => p z ∨ q z) :=
  (hp.neg.both hq.neg).neg.congr fun z => by tauto

theorem implies (hp : Rule p) (hq : Rule q) : Rule (fun z => p z → q z) :=
  (hp.neg.either hq).congr fun _ => imp_iff_not_or.symm

theorem iff (hp : Rule p) (hq : Rule q) : Rule (fun z => p z ↔ q z) :=
  ((hp.implies hq).both (hq.implies hp)).congr fun _ => iff_iff_implies_and_implies.symm

theorem const (P : Prop) : Rule (fun _ => P) := by
  by_cases h : P
  · exact (lt (Form.const 1)).congr fun z => by simp [h]
  · exact (lt (Form.const 0)).congr fun z => by simp [h]

theorem comp (hp : Rule p) (hu : Flat u) : Rule (fun z => p (u z)) := by
  induction hp with
  | lt h => exact lt (h.comp hu)
  | neg _ ih => exact ih.neg
  | both _ _ ih jk => exact ih.both jk

theorem le (hf : Form f) (hg : Form g) : Rule (fun z => f z ≤ g z) :=
  (lt (hf.sub hg)).neg.congr fun z => by simp [sub_pos]

theorem some_index {ι : Type*} [Finite ι] {p : ι → ℂ → Prop} (h : ∀ i, Rule (p i)) :
    Rule fun z => ∃ i, p i z := by
  classical
  let _ := Fintype.ofFinite ι
  suffices hall : ∀ s : Finset ι, Rule (fun z => ∃ i ∈ s, p i z) by
    simpa using hall .univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using const False
  | @insert i s _ ih =>
    exact ((h i).either ih).congr fun z => by simp

theorem every {ι : Type*} [Finite ι] {p : ι → ℂ → Prop} (h : ∀ i, Rule (p i)) :
    Rule fun z => ∀ i, p i z := by
  simpa using (some_index (p := fun i z => ¬ p i z) fun i => (h i).neg).neg
end Rule
end OddFour
