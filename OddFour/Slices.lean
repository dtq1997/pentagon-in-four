module

public import OddFour.Bonds

@[expose] public section

/-! A half-open triangle in affine coordinates. In the basis given by its two
vertices the coefficients are x-y and y. Pair the two corners with each other,
then bisect the remaining parallelogram. No cut line has to be discarded. -/
noncomputable section
open Filter
namespace OddFour
variable {n M : ℕ}

def leg (x y : ℝ) := 0 < y ∧ y ≤ x ∧ x ≤ 1

def corner (x y : ℝ) := 0 < y ∧ y + 1/2 ≤ x ∧ x ≤ 1
def strip (x y : ℝ) := 0 < y ∧ y ≤ 1/4 ∧ y ≤ x ∧ x < y + 1/2

theorem bit_split (p q : Prop) : bit (p ∧ q) + bit (p ∧ ¬q) = bit p := by
  by_cases h : q <;> simp [h]

theorem quarter_sum : (1:ℝ)/4 + 1/4 = 1/2 := by norm_num

theorem cut_leg (x y : ℝ) :
    (corner x y ∨ corner x (y-1/2) → leg x y) ∧
    (strip x y ∨ strip (x-1/4) (y-1/4) → leg x y) ∧
    bit (corner x y) + bit (corner x (y-1/2)) +
      (bit (strip x y) + bit (strip (x-1/4) (y-1/4))) = bit (leg x y) := by
  let rest := leg x y ∧ ¬ (y + 1/2 ≤ x)
  let mid := rest ∧ ¬ (1/2 < y)
  have hp : (0:ℝ) < 1/2 := one_half_pos
  have c : corner x y ↔ leg x y ∧ y + 1/2 ≤ x :=
    ⟨fun h => ⟨⟨h.1,(le_add_of_nonneg_right hp.le).trans h.2.1,h.2.2⟩,h.2.1⟩,
     fun h => ⟨h.1.1,h.2,h.1.2.2⟩⟩
  have d : corner x (y-1/2) ↔ rest ∧ 1/2 < y := by
    rw [corner,sub_pos,sub_add_cancel]
    refine ⟨fun ⟨h,k,l⟩ => ⟨⟨⟨hp.trans h,k,l⟩,?_⟩,h⟩,fun h => ⟨h.2,h.1.1.2⟩⟩
    exact (l.trans_lt (by simpa only [add_halves] using add_lt_add_left h (1/2))).not_ge
  have m : mid ↔ (0 < y ∧ y ≤ x ∧ x < y + 1/2) ∧ y ≤ 1/2 := by
    refine ⟨fun ⟨⟨h,k⟩,l⟩ => ⟨⟨h.1,h.2.1,not_le.mp k⟩,not_lt.mp l⟩,?_⟩
    rintro ⟨⟨h,k,l⟩,t⟩
    exact ⟨⟨⟨h,k,l.le.trans (by simpa only [add_halves] using add_le_add_left t (1/2))⟩,
      l.not_ge⟩,t.not_gt⟩
  have e : strip x y ↔ mid ∧ y ≤ 1/4 := by
    rw [m]
    have ht : (1:ℝ)/4 ≤ 1/2 := by norm_num
    exact ⟨fun h => ⟨⟨⟨h.1,h.2.2⟩,h.2.1.trans ht⟩,h.2.1⟩,
      fun h => ⟨h.1.1.1,h.2,h.1.1.2⟩⟩
  have f : strip (x-1/4) (y-1/4) ↔ mid ∧ ¬ (y ≤ 1/4) := by
    rw [m,strip,sub_pos,sub_le_iff_le_add,quarter_sum,sub_le_sub_iff_right,
      sub_add_eq_add_sub,sub_lt_sub_iff_right,not_le]
    exact ⟨fun h => ⟨⟨⟨lt_trans (by norm_num) h.1,h.2.2⟩,h.2.1⟩,h.1⟩,
      fun h => ⟨h.2,h.1.2,h.1.1.2⟩⟩
  rw [c,d,e,f,bit_split,add_assoc,bit_split,bit_split]
  exact ⟨fun h => h.elim And.left (fun t => t.1.1),
    fun h => (h.elim And.left And.left).1.1,rfl⟩

/-- Quarter-vertex shifts in opposite transverse directions suffice. They
are pulled back to the original plane, so membership is in the actual group. -/
theorem Paired.triangle (P : Parameters n M) {x y : ℂ → ℝ} (hx : Form x) (hy : Form y)
    (hb : ∀ z, leg (x z) (y z) → z ∈ body n) {d e : ℂ}
    (hd : d ∈ shifts n M) (he : e ∈ shifts n M)
    (hu : ∀ z, x (z+d) = x z - 1/4 ∧ y (z+d) = y z - 1/4)
    (hv : ∀ z, x (z+e) = x z - 1/4 ∧ y (z+e) = y z + 1/4) :
    Paired n M (fun z => bit (leg (x z) (y z))) := by
  have move (z : ℂ) : x (z+(d-e)) = x z ∧ y (z+(d-e)) = y z - 1/2 := by
    have h := hv (z+(d-e))
    rw [add_assoc,sub_add_cancel] at h
    rw [(hu z).1,(hu z).2] at h
    exact ⟨(sub_left_inj.mp h.1).symm,by rw [← quarter_sum,← sub_sub,eq_sub_iff_add_eq]; exact h.2.symm⟩
  have hc : Rule (fun z => corner (x z) (y z)) :=
    (Rule.lt hy).both ((Rule.le (hy.add (.const _)) hx).both (Rule.le hx (.const _)))
  have hs : Rule (fun z => strip (x z) (y z)) :=
    (Rule.lt hy).both ((Rule.le hy (.const _)).both ((Rule.le hy hx).both
      ((Rule.le (hy.add (.const _)) hx).neg.congr fun _ => not_le)))
  have h₁ := Paired.patch P hc (shifts.act_eq ((shifts n M).sub_mem hd he))
    (Eventually.of_forall fun z => by
      rw [(move z).1,(move z).2]; exact fun h => hb z ((cut_leg _ _).1 h))
  have h₂ := Paired.patch P hs (shifts.act_eq hd) (Eventually.of_forall fun z => by
    rw [(hu z).1,(hu z).2]; exact fun h => hb z ((cut_leg _ _).2.1 h))
  apply (h₁.add h₂).congr
  refine Eventually.of_forall fun z => ?_
  simp only [Pi.add_apply,(move z).1,(move z).2,(hu z).1,(hu z).2,(cut_leg _ _).2.2]
end OddFour
