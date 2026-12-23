module

public import RegThree.Frame
public import RegThree.Projection

@[expose] public section

/-! The complete endpoint obstruction for mutually inverse linear parts. -/
namespace RegThree
open Function Finset
variable {n : ℕ} {r o t : ℂ} {ρ : Circle} {F : ℕ → Circle → Mass}

private theorem projected (h3 : ¬3 ∣ n) (hρ : Tripled ρ) (h6 : (ρ:ℂ)^6 = 1)
    (he : ∀ j y, F j y + F j (y*ρ⁻¹) + X (y*t)*F j (y*ρ) = row n r o j y)
    (p : ℂ →ₗ[ℚ] ℂ) (hk : p.ker = mesh t) (j : ℕ) : quad p (row n r o j 1) = 0 := by
  have hp : ρ^(3*2) = 1 := Circle.ext (by rw [Circle.coe_pow,Circle.coe_one]; exact h6)
  let C := fun k : ℕ => quad p (row n r o j (↑(ρ^k : Circle)))
  have h (k : ℕ) : quad p (F j (ρ^k)) + quad p (F j (ρ^k*ρ⁻¹)) + quad p (F j (ρ^k*ρ)) = C k := by
    have h0 : p (↑(ρ^k : Circle)*t) = 0 := by
      rw [← LinearMap.mem_ker,hk]
      exact ⟨_,by rw [Circle.coe_pow]; exact pow_mem (sixth_mem h6) k,rfl⟩
    unfold C; rw [← he j (ρ^k),map_add,map_add,quad_shift h0]
  have hs := orbit_sum (F := quad p ∘ F j) (C := C) hp h fun i => by
    unfold C; rw [off_row h3 hρ,map_zero]
  have hs3 : C 3 = C 0 := by
    simp only [C,Circle.coe_pow,pow_zero]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show ((ρ:ℂ)^3)^2 = 1^2 by rw [← pow_mul,one_pow]; exact h6) with hh|hh
    · rw [hh]
    · rw [hh,quad_sign]
  rw [sum_range_succ,sum_range_one,mul_one,hs3] at hs
  have hz : C 0 = 0 := by linear_combination hs/2
  simpa [C] using hz

/-- Neither a rational-angle restriction nor a nonzero displacement is assumed. -/
theorem inverse_obstruction (hn : 5 ≤ n) (h3 : ¬3 ∣ n) (hr : IsPrimitiveRoot r n)
    (hf : ∀ j, HasFiniteSupport (F j))
    (he : ∀ j y, F j y + F j (y*ρ⁻¹) + X (y*t)*F j (y*ρ) = row n r o j y) : False := by
  let b := Equiv.mulRight ρ
  let A := fun y : Circle => hit n y (y*o)
  let B := fun y : Circle => hit n (-y) (y*o)
  have ht : ¬3 ∣ ∑ᶠ y, weight (A y + B y) := by
    rw [show (∑ᶠ y, weight (A y+B y)) = 2*(n:ℤ) from hit_total (by omega) hr (fun y => y*o)]
    omega
  obtain ⟨W,hw⟩ := endpoint_kernel (a := b.symm) (b := b) (s := 0) (t := fun y => y*t)
    (A := A) (B := B) hn h3 hr ht hf (by
      intro j y; rw [Pi.zero_apply,X_zero,one_mul]; exact he j y)
  have hρ := tripled hw
  by_cases hz : t = 0
  · obtain ⟨y,hy⟩ := Function.ne_iff.mp hw.live
    obtain ⟨k,hk,hkp⟩ := hw.period hy
    change (fun x => x * ρ)^[k] y = y at hkp
    rw [mul_right_iterate] at hkp
    have hh : ρ^k = 1 := mul_left_cancel (hkp.trans (mul_one _).symm)
    obtain ⟨m,rfl⟩ := hρ k hh
    exact concentric (o := o) hn h3 hr hρ (by omega) hh F (by simpa [hz] using he)
  have h4 : (ρ:ℂ)^4 ≠ 1 := fun h => (by decide : ¬3 ∣ 4)
    (hρ 4 (Circle.ext (by rw [Circle.coe_pow,Circle.coe_one,h])))
  have h6 : (ρ:ℂ)^6 = 1 := hw.six (fun y => mul_ne_zero (Circle.coe_ne_zero y) hz) (fun y => by
    change ↑(y*ρ) * t = _
    rw [Circle.coe_mul,mul_comm (y:ℂ),mul_assoc]) h4
  exact quad_obstruction hn h3 hr (projected h3 hρ h6 he)
end RegThree
