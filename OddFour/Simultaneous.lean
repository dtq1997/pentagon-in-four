module

public import OddFour.Paint

@[expose] public section

/-! Lower every active centre of one colour simultaneously. Only the two
endpoints (and their mirrors) can see a changed source. -/
noncomputable section
open Complex Set Filter Pentagon
open scoped Classical
namespace OddFour
variable {n M R : ℕ} {E F : Set ℂ} {p : ℂ → Prop} {Q : ℝ} {c z : ℂ}

def Falls (n M : ℕ) (E F : Set ℂ) (z : ℂ) := ∃ k : ℕ, degree n M E z = degree n M F z + 2*k

theorem Falls.good (h : Falls n M E F z) (hg : Good n M Q E z) :
    Good n M Q F z ∧ (degree n M F z = 3 → degree n M E z = 3) := by
  obtain ⟨k,hk⟩ := h
  unfold Good at *
  have hl := hit_le_one (body n) z
  rcases hg with h|⟨h,hz,hs⟩
  · exact ⟨.inl (by omega),by omega⟩
  have he : hit (body n) z = 1 := by simp [hit,hz]
  exact ⟨or_iff_not_imp_left.mpr (fun e => ⟨by omega,hz,hs⟩),fun _ => h⟩

theorem degree_congr (h : ∀ i, act (motions n M i)⁻¹ z ∈ E ↔ act (motions n M i)⁻¹ z ∈ F) :
    degree n M E z = degree n M F z := by
  unfold degree preimageCount
  congr 1
  apply Finset.filter_congr; intro i _
  simpa only [planar,mem_preimage,preimages_eq_inv,act] using h i

namespace Parameters
variable (P : Parameters n M)

theorem ends_fall {x y : P.Node R} {i : Fin 4} (hy : y.val = P.neighbor x.val i)
    (h : ∀ w : P.Node R, Falls n M E F (P.point w c)) (j : Fin 4) :
    Falls n M E F (act (motions n M j) (act (P.src x i) c)) := by
  have hh {a : Plane} (w : P.Node R) (ha : represents a (atPoint M w.val (complexToPlane c))) :
      ∃ k : ℕ, preimageCount n M (planar E) a = preimageCount n M (planar F) a + 2*k := by
    rcases ha with rfl|rfl <;> simpa only [Falls,degree,P.plane_point,preimageCount_reflect] using h w
  have he := P.endpoints x.val (complexToPlane c) i
  dsimp only at he
  rw [← hy] at he
  simp only [Falls,degree,show ∀ g z, complexToPlane (act g z) = g (complexToPlane z) from
    fun g z => by simp [act]]
  rw [← show complexToPlane (act (P.src x i) c) = P.src x i (complexToPlane c) by simp [act],P.plane_src]
  have hr {a b : Plane} (ha : represents a b) : represents (reflectIsometry a) b := by
    rcases ha with rfl|rfl
    · exact .inr rfl
    exact .inl (reflectIsometry_involutive _)
  rcases he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> fin_cases j
  · exact hh x h₁
  · exact hh y h₂
  · exact hh x (hr h₁)
  · exact hh y (hr h₂)
  · exact hh y h₁
  · exact hh x h₂
  · exact hh y (hr h₁)
  · exact hh x (hr h₂)

theorem local_paint (hp : P.Apart R p) (hr : P.Reducible R)
    (hb : ∀ z, scaleNorm M z ≤ R + Q → z ∈ body n) (hg : ∀ᶠ z in clean n M, Good n M Q E z) :
    ∀ᶠ c in clean n M, Active n M p E c → degree n M (P.paint R p E) c = 1 ∧
      ∀ (x : P.Node R) i, P.diff R E c x i → ∀ j,
        Falls n M E (P.paint R p E) (act (motions n M j) (act (P.src x i) c)) := by
  filter_upwards [hg,clean_orbit hg,clean_free] with c hc h hf ha
  obtain ⟨_,hmem,hs⟩ := hc.resolve_left (by have := hit_le_one (body n) c; have := ha.2; omega)
  have ht := hr E c ha.2 fun x => by
    have hx := hb _ ((P.point_bound x c).trans (by gcongr))
    rcases h _ (P.W_mem x) with he|⟨he,_⟩
    · exact (hit_pos.mpr hx).trans_eq he.symm
    exact (show 0 < (3 : ℕ) by decide).trans_eq he.symm
  have he := P.paint_input hp ha hmem hf ht
  have hl (x : P.Node R) : Falls n M E (P.paint R p E) (P.point x c) := by
    rw [Falls,← P.input_total,← P.input_total,he]; exact ht.lower _
  constructor
  · simpa only [P.input_total,P.point_root] using (show total (P.input R (P.paint R p E) c) (P.rootNode R) = 1 by
      rw [he]; exact ht.center)
  intro x i hd j
  exact P.ends_fall (x := x) (y := ⟨_,ht.internal x i hd⟩) (i := i) rfl hl j

theorem simultaneous (hp : P.Apart R p) (hr : P.Reducible R)
    (hb : ∀ z, scaleNorm M z ≤ R + Q → z ∈ body n) (hg : ∀ᶠ z in clean n M, Good n M Q E z) :
    ∀ᶠ z in clean n M, Good n M Q (P.paint R p E) z ∧
      (degree n M (P.paint R p E) z = 3 → degree n M E z = 3 ∧ ¬p z) := by
  have hl := P.local_paint hp hr hb hg
  filter_upwards [hg,hl,clean_orbit hl] with z hz h h'
  have hf : Falls n M E (P.paint R p E) z := by
    by_cases hs : ∃ j, act (motions n M j)⁻¹ z ∈ P.flips R p E
    · obtain ⟨j,hj⟩ := hs
      obtain ⟨c,ha,x,i,hd,he⟩ := P.flip_iff.mp hj
      have he' : act ((P.src x i)⁻¹ * (motions n M j)⁻¹) z = c := by rw [act_mul,← he,act_inv]
      have hc := h' _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ (P.src_mem x i))
        (Subgroup.inv_mem _ (motion_mem n M j)))
      rw [he'] at hc
      simpa only [he,act_inv'] using (hc ha).2 x i hd j
    refine ⟨0,?_⟩
    rw [mul_zero,add_zero]
    apply degree_congr; intro j
    have hn := not_exists.mp hs j
    simp only [paint,toggle,mem_ofPred_eq,hn,iff_false,not_not]
  obtain ⟨hgood,he⟩ := hf.good hz
  exact ⟨hgood,fun e => ⟨he e,fun hp' => by have := (h ⟨hp',he e⟩).1; omega⟩⟩
end Parameters
end OddFour
