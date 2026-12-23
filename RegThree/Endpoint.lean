module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Complex.Circle
public import RegThree.Mass

@[expose] public section

noncomputable section
/-! A direction is encoded by twice its angle, so reversing a segment does not change it. -/
namespace RegThree
open Complex Finset
open scoped ComplexConjugate

def axis (z : ℂ) : ℂ := z / conj z

@[simp] theorem axis_neg (z : ℂ) : axis (-z) = axis z := by simp [axis]

theorem axis_mul (z w : ℂ) : axis (z*w) = axis z * axis w := by
  rw [axis,axis,axis,map_mul,mul_div_mul_comm]

theorem axis_div (z w : ℂ) : axis (z/w) = axis z / axis w := by
  rw [axis,axis,axis,map_div₀,div_div_div_comm]

theorem axis_unit {z : ℂ} (h : ‖z‖ = 1) : axis z = z^2 := by
  rw [axis,← inv_eq_conj h,div_inv_eq_mul,sq]

theorem axis_ne {z : ℂ} (hz : z ≠ 0) : axis z ≠ 0 := div_ne_zero hz ((map_ne_zero (starRingEnd ℂ)).mpr hz)

theorem axis_real {z : ℂ} (hz : z ≠ 0) : axis z = 1 ↔ z.im = 0 := by
  rw [axis,div_eq_one_iff_eq ((map_ne_zero (starRingEnd ℂ)).mpr hz),eq_comm,conj_eq_iff_im]

theorem cancels_skew {d e : ℂ} (hd : d ≠ 0) (he : e ≠ 0) (h : axis e ≠ axis d) :
    Cancels (diff d) (diff e) := by
  have hne : (e/d).im ≠ 0 := by
    rwa [ne_eq,← axis_real (div_ne_zero he hd),axis_div,div_eq_one_iff_eq (axis_ne hd)]
  let φ : ℂ →+ ℝ := {
    toFun := fun z => (z/d).im / (e/d).im
    map_zero' := by simp
    map_add' := by intros; simp [add_div] }
  apply cancels_diff φ
  · change (d/d).im / _ = 0; simp [hd]
  · exact div_self hne

variable {n : ℕ} {r : ℂ}

theorem four_axes (hn : 5 ≤ n) (h3 : ¬ 3 ∣ n) (hr : IsPrimitiveRoot r n) :
    Set.InjOn (fun j : ℕ => axis (r^j)) ↑(range 4) := by
  have hu (j : ℕ) : ‖r^j‖ = 1 := by
    rw [Complex.norm_pow,norm_eq_one_of_pow_eq_one hr.pow_eq_one (by omega),one_pow]
  intro i hi j hj h
  simp only [Finset.mem_coe,mem_range] at hi hj
  dsimp only at h
  rw [axis_unit (hu i),axis_unit (hu j)] at h
  by_cases hn5 : n = 5
  · subst n
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
    · exact hr.pow_inj (by omega) (by omega) h
    · have h5 (k : ℕ) : (r^k)^5 = 1 := by rw [← pow_mul,mul_comm,pow_mul,hr.pow_eq_one,one_pow]
      have he := h5 i
      rw [h,Odd.neg_pow (by decide : Odd 5),h5 j] at he
      norm_num at he
  · rw [← pow_mul,← pow_mul] at h
    have := hr.pow_inj (by omega) (by omega) h
    omega

/-- Among four rotations one avoids all three factors of a fixed adjacent minor. -/
theorem avoid_three (hn : 5 ≤ n) (h3 : ¬ 3 ∣ n) (hr : IsPrimitiveRoot r n)
    (d u v w : ℂ) (hd : d ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ j : ℕ, Cancels (diff d) (diff (r^j*u)) ∧ Cancels (diff d) (diff (r^j*v)) ∧
      Cancels (diff d) (diff (r^j*w)) := by
  classical
  let f := fun z => axis d / axis z
  let s := ({f u, f v, f w} : Finset ℂ)
  have hc : s.card < ((range 4).image (fun j => axis (r^j))).card := by
    rw [card_image_of_injOn (four_axes hn h3 hr),card_range]
    have h₁ := card_insert_le (f u) ({f v, f w} : Finset ℂ)
    have h₂ := card_insert_le (f v) ({f w} : Finset ℂ)
    rw [card_singleton] at h₂
    dsimp [s]; omega
  obtain ⟨_,hh,hnm⟩ := exists_mem_notMem_of_card_lt_card hc
  obtain ⟨j,_,rfl⟩ := mem_image.mp hh
  have go {z : ℂ} (hz : z ≠ 0) (hs : f z ∈ s) : Cancels (diff d) (diff (r^j*z)) := by
    apply cancels_skew hd (mul_ne_zero (pow_ne_zero _ (hr.ne_zero (by omega))) hz)
    rw [ne_eq,axis_mul,← eq_div_iff (axis_ne hz)]
    exact fun h => hnm (by rw [h]; exact hs)
  exact ⟨j,go hu (by simp [s]),go hv (by simp [s]),go hw (by simp [s])⟩
end RegThree

/-! The same adjacent minor for odd and even polygons. -/
namespace RegThree

def edge (r : ℂ) (j : ℕ) := X (r^(j+1)) - X (r^j)

def opp (r : ℂ) (j : ℕ) := X (-r^(j+1)) - X (-r^j)

def minor (r : ℂ) (j : ℕ) := edge r j * opp r (j+1) - edge r (j+1) * opp r j

private theorem two_diff (a b : ℂ) : X b - X a = X a * diff (b-a) := by
  rw [diff,mul_sub,X_mul,add_sub_cancel,mul_one]

private theorem mirror_diff (a b : ℂ) : X (-b) - X (-a) = -X (-a-b) * (X b - X a) := by
  rw [neg_mul,mul_sub,X_mul,X_mul,sub_add_cancel,show -a-b+a = -b by abel,neg_sub]

private theorem factor (a b c : ℂ) :
    (X b-X a)*(X (-c)-X (-b)) - (X c-X b)*(X (-b)-X (-a)) =
      X (a-c) * diff (b-a) * diff (c-b) * diff (c-a) := by
  have he : X (-a-b) - X (-b-c) = X (-b-c) * diff (c-a) := by
    rw [two_diff,show -a-b-(-b-c) = c-a by abel]
  calc
    _ = (X b-X a)*(X c-X b)*(X (-a-b)-X (-b-c)) := by
      rw [mirror_diff b c,mirror_diff a b]; ring
    _ = _ := by
      rw [he,two_diff a b,two_diff b c,
        show X (a-c) = X a * X b * X (-b-c) by rw [X_mul,X_mul]; congr 1; abel]
      ring

theorem minor_factor (r : ℂ) (j : ℕ) : minor r j =
    X (r^j-r^(j+2))*diff (r^j*(r-1))*diff (r^j*(r^2-r))*diff (r^j*(r^2-1)) := by
  rw [minor,edge,edge,opp,opp,factor,
    show r^(j+1)-r^j = r^j*(r-1) by rw [pow_succ,mul_sub,mul_one],
    show r^(j+1+1)-r^(j+1) = r^j*(r^2-r) by rw [mul_sub,← pow_add,← pow_succ],
    show r^(j+1+1)-r^j = r^j*(r^2-1) by rw [mul_sub,← pow_add,mul_one]]

/-- The only directional test is avoidance of three factors by four rotations. -/
theorem minor_primitive {n : ℕ} {r : ℂ} (hn : 5 ≤ n) (h3 : ¬ 3 ∣ n) (hr : IsPrimitiveRoot r n) :
    minor r 0 ≠ 0 ∧ Clears (minor r) (minor r 0) := by
  have ha := sub_ne_zero.mpr (hr.ne_one (by omega))
  have hb : r^2-r ≠ 0 := sub_ne_zero.mpr (by
    intro he
    have := hr.pow_inj (i := 2) (j := 1) (by omega) (by omega) (by simpa using he)
    omega)
  have hc := sub_ne_zero.mpr (hr.pow_ne_one_of_pos_of_lt (l := 2) (by decide) (by omega))
  have clear {d} (hd : d ≠ 0) : Clears (minor r) (diff d) := by
    obtain ⟨j,hj,hk,hl⟩ := avoid_three hn h3 hr d _ _ _ hd ha hb hc
    apply Cancels.clears (i := j)
    rw [minor_factor]
    exact (((cancels_unit _ (X_unit _)).mul hj).mul hk).mul hl
  rw [minor_factor]
  simp only [pow_zero,one_mul]
  exact ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero (X_unit _).ne_zero (diff_ne ha)) (diff_ne hb)) (diff_ne hc),
    (((clears_of_unit _ (X_unit _)).mul (clear ha)).mul (clear hb)).mul (clear hc)⟩
end RegThree

/-! Endpoint equations in moving coordinates. -/
namespace RegThree
open Function
variable {Y : Type*} {a b : Equiv.Perm Y} {s t : Y → ℂ} {n : ℕ} {r : ℂ}

/-- When the frame matches both outer orientations, both terms contribute.
The weights count the frames with multiplicity, hence `4*n` in either parity (`2*n` for rotations alone). -/
theorem endpoint_kernel {F : ℕ → Y → Mass} {A B : Y → Mass}
    (hn : 5 ≤ n) (h3 : ¬3 ∣ n) (hr : IsPrimitiveRoot r n)
    (ht : ¬3 ∣ ∑ᶠ y, weight (A y + B y))
    (hf : ∀ j, HasFiniteSupport (F j))
    (he : ∀ j y, F j y + X (s y)*F j (a y) + X (t y)*F j (b y) = edge r j*A y + opp r j*B y) :
    ∃ W, Kernel a b s t W := by
  let H := fun j => opp r j - edge r j
  let N := fun j y => F j y * H (j+1) - F (j+1) y * H j
  obtain ⟨hd,hc⟩ := minor_primitive hn h3 hr
  apply kernel_of_minors (N := N) (C := fun y => A y+B y) hd hc ht
  · exact fun j => ((hf j).fun_mul_left _).fun_sub ((hf (j+1)).fun_mul_left _)
  · intro j y
    dsimp only [N,H,minor]
    linear_combination (opp r (j+1)-edge r (j+1))*he j y - (opp r j-edge r j)*he (j+1) y

end RegThree

/-! Outer rows in positively oriented coordinates. -/
namespace RegThree
open Function

def hit (n : ℕ) (y z : ℂ) : Mass := if y^n = 1 then X z else 0

def row (n : ℕ) (r o : ℂ) (j : ℕ) (y : ℂ) : Mass :=
  edge r j * hit n y (y*o) + opp r j * hit n (-y) (y*o)

variable {n : ℕ} {r : ℂ}

theorem hit_count (hn : 0 < n) (hr : IsPrimitiveRoot r n) (f : Circle → ℂ) :
    HasFiniteSupport (fun y : Circle => weight (hit n y (f y))) ∧
    (∑ᶠ y : Circle, weight (hit n y (f y))) = (n:ℤ) := by
  classical
  let : NeZero n := ⟨hn.ne'⟩
  have hu := Complex.norm_eq_one_of_pow_eq_one hr.pow_eq_one hn.ne'
  let v : Fin n → Circle := fun i => ⟨r^i.val,by change r^i.val ∈ Metric.sphere (0:ℂ) 1; rw [Metric.mem_sphere,dist_zero_right,Complex.norm_pow,hu,one_pow]⟩
  have hv : Injective v := fun i j e => Fin.ext (hr.pow_inj i.isLt j.isLt (congrArg Subtype.val e))
  have hs : support (fun y : Circle => weight (hit n y (f y))) ⊆ Set.range v := by
    intro y hy
    have hy' : (y:ℂ)^n = 1 := by by_contra he; exact hy (by simp [hit,he])
    obtain ⟨i,hi,he⟩ := hr.eq_pow_of_pow_eq_one hy'
    exact ⟨⟨i,hi⟩,Circle.ext he⟩
  have h (i : Fin n) : (v i:ℂ)^n = 1 := by
    dsimp [v]; rw [← pow_mul,mul_comm,pow_mul,hr.pow_eq_one,one_pow]
  refine ⟨(Set.finite_range v).subset hs,?_⟩
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.image v) _ (by simpa using hs),
      Finset.sum_image hv.injOn]
  simp [hit,h]

theorem hit_total (hn : 0 < n) (hr : IsPrimitiveRoot r n) (f : Circle → ℂ) :
    (∑ᶠ y : Circle, weight (hit n y (f y) + hit n (-y) (f y))) = 2 * (n:ℤ) := by
  obtain ⟨hf,he⟩ := hit_count hn hr f
  obtain ⟨hg,hd⟩ := hit_count hn hr (fun y => f (-y))
  let g := fun y : Circle => weight (hit n y (f (-y)))
  have hh : HasFiniteSupport (fun y : Circle => g (-y)) := HasFiniteSupport.comp_of_injective (f := g) (g := Neg.neg) neg_injective hg
  simp only [map_add,show ∀ y : Circle, weight (hit n (-y) (f y)) = g (-y) from fun y => by simp [g]]
  rw [finsum_add_distrib hf hh,he,show (∑ᶠ y : Circle, g (-y)) = (n:ℤ) from
    (show (∑ᶠ y : Circle, g (-y)) = ∑ᶠ y, g y from finsum_comp_equiv (Equiv.neg Circle)).trans hd,two_mul]
end RegThree
