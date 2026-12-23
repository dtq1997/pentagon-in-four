module

public import OddFour.Outer
public import OddFour.Orbit

@[expose] public section

/-! `finite.md` lines 83–100. The translation subgroup of the actual motion
 group. Pair opposite exponents in the geometric sum for the primitive root r². -/
noncomputable section
open Complex Pentagon Finset
open scoped ComplexConjugate
namespace OddFour
variable {n M : ℕ}

def shifts (n M : ℕ) : AddSubgroup ℂ where
  carrier := {a | ∃ g ∈ motionGroup n M, ∀ z : ℂ, g (complexToPlane z) = complexToPlane (z + a)}
  zero_mem' := ⟨1,Subgroup.one_mem _,fun z => by rw [add_zero]; rfl⟩
  add_mem' := by
    rintro a b ⟨g,hg,eg⟩ ⟨k,hk,ek⟩
    exact ⟨k*g,Subgroup.mul_mem _ hk hg,fun z => by rw [IsometryEquiv.mul_apply,eg,ek,add_assoc]⟩
  neg_mem' := by
    rintro a ⟨g,hg,eg⟩
    refine ⟨g⁻¹,Subgroup.inv_mem _ hg,fun z => g.injective ?_⟩
    rw [IsometryEquiv.apply_inv_self,eg,neg_add_cancel_right]

theorem shifts_rot {a : ℂ} (h : a ∈ shifts n M) : rot n * a ∈ shifts n M := by
  obtain ⟨g,hg,eg⟩ := h
  have ht := Parameters.turn_mem n M
  refine ⟨_,(motionGroup n M).mul_mem ht ((motionGroup n M).mul_mem hg (Subgroup.inv_mem _ ht)),?_⟩
  intro z
  rw [IsometryEquiv.mul_apply,IsometryEquiv.mul_apply,turn_back,eg,turn_complex]
  change complexToPlane (go n M _) = _
  rw [go_eq,add_sub_right_comm,mul_add,← go_eq,go_back]

theorem shifts_pow {a : ℂ} (h : a ∈ shifts n M) (j : ℕ) : rot n ^ j * a ∈ shifts n M := by
  induction j with
  | zero => simpa
  | succ i ih => rw [pow_succ',mul_assoc]; exact shifts_rot ih

theorem shifts_diff {a : ℂ} {k : ℕ} (h : (1 - rot n ^ k) * a ∈ shifts n M) (j : ℕ) :
    (1 - (rot n ^ k) ^ j) * a ∈ shifts n M := by
  induction j with
  | zero => simp
  | succ i ih =>
    convert (shifts n M).add_mem h (shifts_pow ih k) using 1
    rw [pow_succ']; ring

theorem shifts_base (n M : ℕ) : (1 - rot n ^ 2) * (1 - rot n) / (4 * (M : ℂ)) ∈ shifts n M := by
  have hs := Parameters.reflect_mem n M
  have ht := Parameters.turn_mem n M
  have h : ((rot n)⁻¹ - 1) * delta n M ∈ shifts n M := by
    have hsg := (motionGroup n M).mul_mem hs ht
    refine ⟨_,(motionGroup n M).mul_mem hsg hsg,?_⟩
    intro z
    have he : conj (delta n M) = -delta n M := by
      simp only [delta,map_div₀,map_sub,map_mul,map_ofNat,map_natCast,conj_rot,map_inv₀,inv_inv]
      rw [← neg_div,neg_sub]
    simp only [IsometryEquiv.mul_apply,turn_delta,reflect_complex,map_mul,map_sub,conj_rot,
      starRingEnd_self_apply,map_inv₀,inv_inv,map_neg,neg_neg,he]
    congr 1
    field_simp [rot_ne]; ring
  convert (shifts n M).neg_mem (shifts_pow h 2) using 1
  unfold delta
  simp only [← mul_div_assoc,← neg_div]
  congr 1
  field_simp [rot_ne]; ring

/-- Pair powers j and n-j; neither member is the missing constant term. -/
theorem root_pairs {m : ℕ} {a : ℂ} (ha : IsPrimitiveRoot a n) (hn : 1 < n) (he : n = 2*m+1) :
    ∑ i ∈ range m, (1 - a^(i+1)) * (1 - a^(n-1-i)) = (n : ℂ) := by
  have hs := ha.geom_sum_eq_zero hn
  rw [show n = (m+m)+1 by omega,sum_range_succ',sum_range_add,pow_zero,
    ← sum_range_reflect (fun i => a ^ (m + i + 1))] at hs
  have ht : ∑ i ∈ range m, a ^ (n-1-i) = ∑ i ∈ range m, a ^ (m + (m-1-i) + 1) := by
    refine sum_congr rfl fun i hi => ?_
    rw [show n-1-i = m + (m-1-i) + 1 by have := mem_range.mp hi; omega]
  calc
    _ = ∑ i ∈ range m, ((2 : ℂ) - a^(i+1) - a^(n-1-i)) := by
      refine sum_congr rfl fun i hi => ?_
      have h : a^(i+1) * a^(n-1-i) = 1 := by
        rw [← pow_add,show i+1+(n-1-i) = n by have := mem_range.mp hi; omega,ha.pow_eq_one]
      linear_combination h
    _ = _ := by
      rw [sum_sub_distrib,sum_sub_distrib,ht,sum_const,card_range,nsmul_eq_mul,he]
      push_cast
      linear_combination -hs

namespace Parameters
variable (P : Parameters n M)
include P

theorem small_quarter : (n : ℂ) / (4 * (M : ℂ)) ∈ shifts n M := by
  obtain ⟨m,hm⟩ := P.odd
  have hr := P.prim.pow_of_coprime 2 (Nat.coprime_two_left.mpr P.odd)
  rw [← root_pairs hr (by have := P.large; omega) hm,Finset.sum_div]
  apply AddSubgroup.sum_mem
  intro i _
  have hb := shifts_base n M
  rw [mul_div_assoc] at hb ⊢
  have hc := shifts_diff hb (i+1)
  rw [← mul_div_assoc,mul_comm (1 - _ ^ (i+1)),mul_div_assoc] at hc ⊢
  have hd := shifts_diff (k := 1) (a := (1-(rot n ^ 2)^(i+1))/(4*(M : ℂ)))
    (by simpa only [pow_one] using hc) (2*(n-1-i))
  simpa only [pow_one,pow_mul] using hd

theorem quarter_shift (hM : n ∣ M) {a : ℂ} (ha : a^n = 1) : a/4 ∈ shifts n M := by
  obtain ⟨k,hk⟩ := hM
  have hm : (M : ℂ) ≠ 0 := by exact_mod_cast P.pos.ne'
  have h := (shifts n M).nsmul_mem P.small_quarter k
  rw [nsmul_eq_mul,← mul_div_assoc,mul_comm (k : ℂ),← Nat.cast_mul,← hk,
      show (M : ℂ) / (4*M) = 1/4 by field_simp] at h
  let _ : NeZero n := ⟨P.npos.ne'⟩
  obtain ⟨j,_,rfl⟩ := P.prim.eq_pow_of_pow_eq_one ha
  simpa only [← mul_div_assoc,mul_one] using shifts_pow h j
end Parameters
end OddFour
