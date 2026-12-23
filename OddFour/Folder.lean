module

public import OddFour.FoldWord

@[expose] public section

/-! Fold all endpoints by the same finite rule. On a central box the
identity has priority. A compact cover avoids any enumeration bound. -/
noncomputable section
open Complex Pentagon Set Finset
open scoped Classical
namespace OddFour
variable {n M : ℕ} {B : ℝ} {ι : Type}

structure Folder (n M : ℕ) (B : ℝ) (ι : Type) where
  step : ι → Rigid
  mem : ∀ i, step i ∈ motionGroup n M
  cell : ι → ℂ → Prop
  rule : ∀ i, Rule (cell i)
  cover : ∀ z ∈ body n, ∃! i, cell i z
  bound : ∀ i z, cell i z → scaleNorm M (act (step i)⁻¹ z) ≤ 2*B
  fix : ∀ i z, cell i z → scaleNorm M z ≤ B → act (step i)⁻¹ z = z

theorem Rule.partition [Fintype ι] {p : ι → ℂ → Prop} (hp : ∀ i, Rule (p i)) :
    ∃ q : ι → ℂ → Prop, (∀ i, Rule (q i)) ∧ (∀ i z, q i z → p i z) ∧
      ∀ z, (∃ i, p i z) → ∃! i, q i z := by
  let f := Fintype.equivFin ι
  refine ⟨fun i z => p i z ∧ ∀ j, p j z → f i ≤ f j,
    fun i => (hp i).both (Rule.every fun j => (hp j).implies (.const _)),fun _ _ h => h.1,?_⟩
  rintro z ⟨i,hi⟩
  obtain ⟨k,hk,h⟩ := (univ.filter (fun j => p j z)).exists_min_image f ⟨i,by simp [hi]⟩
  have hm j (hj : p j z) := h j (by simp [hj])
  exact ⟨k,⟨(mem_filter.mp hk).2,hm⟩,fun j hj => f.injective
    (le_antisymm (hj.2 k (mem_filter.mp hk).2) (hm j hj.1))⟩

def box (M : ℕ) (B : ℝ) (z : ℂ) := |z.re*(M : ℝ)| ≤ B ∧ |z.im*(M : ℝ)| ≤ B

theorem box_rule (M : ℕ) (B : ℝ) : Rule (box M B) := by
  have h {f : ℂ → ℝ} (hf : Form f) : Rule (fun z => |f z*(M : ℝ)| ≤ B) := by
    have hs := hf.scale M
    exact ((Rule.le (.const (-B)) hs).both (Rule.le hs (.const B))).congr fun _ => by rw [abs_le,mul_comm]
  exact (h Form.re).both (h Form.im)

theorem to_box {z : ℂ} (h : scaleNorm M z ≤ B) : box M B z := by
  simp only [box,abs_mul,Nat.abs_cast]
  exact ⟨(mul_le_mul_of_nonneg_right (abs_re_le_norm z) (Nat.cast_nonneg _)).trans h,
    (mul_le_mul_of_nonneg_right (abs_im_le_norm z) (Nat.cast_nonneg _)).trans h⟩

theorem box_bound {z : ℂ} (h : box M B z) : scaleNorm M z ≤ 2*B := by
  simp only [box,abs_mul,Nat.abs_cast] at h
  apply le_trans (mul_le_mul_of_nonneg_right (Complex.norm_le_abs_re_add_abs_im z) (Nat.cast_nonneg _))
  rw [add_mul,two_mul]; exact add_le_add h.1 h.2

theorem Parameters.folder (P : Parameters n M) (hb : 13 ≤ B) :
    ∃ (ι : Type) (_ : Fintype ι), Nonempty (Folder n M B ι) := by
  obtain ⟨D⟩ := P.grid
  let U := fun t : ℤ × ℤ => {z : ℂ | scaleNorm M (z-D.vec t.1 t.2) < B}
  have ho (t) : IsOpen (U t) := isOpen_lt (by unfold scaleNorm; fun_prop) continuous_const
  have hu : Metric.closedBall (0 : ℂ) 1 ⊆ ⋃ t, U t := by
    intro z _
    obtain ⟨i,j,h⟩ := D.near z
    exact mem_iUnion.mpr ⟨(i,j),lt_of_le_of_lt h (by linarith)⟩
  obtain ⟨s,hs⟩ := (isCompact_closedBall _ _).elim_finite_subcover U ho hu
  let t := insert (0,0) s
  let f (i : ↥t) := tr (D.vec i.val.1 i.val.2)
  have hm (i) : f i ∈ motionGroup n M := D.mem _ _
  let p (i : ↥t) (z : ℂ) := box M B (act (f i)⁻¹ z) ∧ (box M B z → f i = 1)
  have hr (i) : Rule (p i) := ((box_rule M B).comp (act_flat (Subgroup.inv_mem _ (hm i)))).both
    ((box_rule M B).implies (.const _))
  obtain ⟨q,hq,hp,h⟩ := Rule.partition hr
  refine ⟨↥t,inferInstance,⟨⟨f,hm,q,hq,?_,fun i z hz => box_bound (hp i z hz).1,?_⟩⟩⟩
  · intro z hz
    apply h
    by_cases he : box M B z
    · exact ⟨⟨(0,0),Finset.mem_insert_self _ _⟩,by simp [p,f,he]⟩
    obtain ⟨k,hk,hk'⟩ := mem_iUnion₂.mp (hs (by simpa [Metric.mem_closedBall] using body_size hz))
    refine ⟨⟨k,Finset.mem_insert_of_mem hk⟩,?_,fun e => (he e).elim⟩
    simp only [f,← tr_neg,act_tr,← sub_eq_add_neg]
    exact to_box (le_of_lt hk')
  · intro i z hz h'
    rw [(hp i z hz).2 (to_box h'),inv_one,act_one]
end OddFour
