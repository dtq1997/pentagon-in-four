module

public import Pentagon.Plane
public import OddFour.Rules
public import Mathlib.Analysis.Convex.KreinMilman

@[expose] public section

/-! A compact cell cut out by finitely many affine inequalities is a finite
convex hull. An extreme point is determined by its tight inequalities: if
a second point satisfies those equalities we can move a little both ways. -/
noncomputable section
open Set Filter Pentagon Topology
open scoped Classical
namespace OddFour

abbrev Cut := {f : ℂ → ℝ // Form f}

def evalCut (f : Cut) (x : Plane) := f.val (complexToPlane.symm x)

theorem cut_form (f : Cut) : ∃ a b c : ℝ, ∀ x : Plane, evalCut f x = a*x 0 + b*x 1 + c := by
  obtain ⟨a,b,c,h⟩ := f.property
  refine ⟨a,b,c,fun x => ?_⟩
  obtain ⟨z,rfl⟩ := complexToPlane.surjective x
  rw [evalCut,LinearIsometryEquiv.symm_apply_apply,h]; rfl

theorem cut_cont (f : Cut) : Continuous (evalCut f) := by
  obtain ⟨a,b,c,h⟩ := cut_form f
  rw [show evalCut f = _ from funext h]; fun_prop

theorem cut_combo (f : Cut) (x y : Plane) {a b : ℝ} (h : a+b = 1) :
    evalCut f (a • x + b • y) = a * evalCut f x + b * evalCut f y := by
  obtain ⟨u,v,w,e⟩ := cut_form f
  simp only [e,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  linear_combination -w * h

def cell (s : Finset Cut) : Set Plane := {x | ∀ f ∈ s, 0 ≤ evalCut f x}

variable {s : Finset Cut} {x y : Plane}

theorem cell_closed (s : Finset Cut) : IsClosed (cell s) := by
  simp only [cell,ofPred_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun _ => isClosed_le continuous_const (cut_cont f)

theorem cell_convex (s : Finset Cut) : Convex ℝ (cell s) := by
  intro x hx y hy a b ha hb h f hf
  rw [cut_combo _ _ _ h]
  exact add_nonneg (mul_nonneg ha (hx _ hf)) (mul_nonneg hb (hy _ hf))

theorem cell_extreme (hx : x ∈ extremePoints ℝ (cell s))
    (hy : ∀ f ∈ s, evalCut f x = 0 → evalCut f y = 0) : x = y := by
  obtain ⟨hm,he⟩ := (cell_convex s).mem_extremePoints_iff_forall_add_sub.mp hx
  have hl : ∀ᶠ t : ℝ in 𝓝 0, x + t • (y-x) ∈ cell s := by
    apply (eventually_all_finite s.finite_toSet).mpr
    intro f hf
    rcases (hm f hf).eq_or_lt with hz|hp
    · apply Eventually.of_forall; intro t
      rw [show x + t • (y-x) = (1-t) • x + t • y by rw [smul_sub,sub_smul,one_smul]; abel,
        cut_combo _ _ _ (sub_add_cancel _ _),hz.symm,hy f hf hz.symm]
      simp
    have hc : Continuous (fun t : ℝ => evalCut f (x + t • (y-x))) := (cut_cont f).comp (by fun_prop)
    exact (hc.continuousAt.eventually (le_mem_nhds (by simpa using hp)))
  have hr := (continuous_neg.tendsto (0 : ℝ)).eventually (by simpa using hl :
    ∀ᶠ t : ℝ in 𝓝 (-0), x + t • (y-x) ∈ cell s)
  obtain ⟨t,⟨hp,hn⟩,ht⟩ := (((hl.and hr).filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin)).exists
  have h := he _ hp (by simpa only [neg_smul,sub_eq_add_neg] using hn)
  exact (sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left ht.ne')).symm

theorem finite_vertices (s : Finset Cut) : (extremePoints ℝ (cell s)).Finite := by
  let active (x : Plane) (f : ↥s) := evalCut f.val x = 0
  apply Set.Finite.of_injOn (f := active) (mapsTo_univ _ _) _ (finite_univ)
  intro x hx y _ h
  exact cell_extreme hx fun f hf => (Iff.of_eq (congrFun h ⟨f,hf⟩)).mp

theorem cell_hull (hs : IsCompact (cell s)) : ∃ V : Finset Plane, convexHull ℝ (V : Set Plane) = cell s := by
  have h := finite_vertices s
  refine ⟨h.toFinset,?_⟩
  rw [h.coe_toFinset,← (h.isCompact_convexHull ℝ).isClosed.closure_eq]
  exact closure_convexHull_extremePoints hs (cell_convex _)
end OddFour
