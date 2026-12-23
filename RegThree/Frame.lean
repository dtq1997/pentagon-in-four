module

public import RegThree.Endpoint
public import RegThree.Moments
public import RegThree.Six

@[expose] public section

/-! Feed an actual nonzero point-mass kernel to the rotation and transport tests. -/
namespace RegThree
open Function AddMonoidAlgebra
variable {Y : Type*} {a b : Equiv.Perm Y} {s t : Y → ℂ} {W : Y → Mass}

private theorem Kernel.coeffs (hw : Kernel a b s t W) (y z) :
    (W y).coeff z + (W (a y)).coeff (z-s y) + (W (b y)).coeff (z-t y) = 0 := by
  have h := congrArg (fun p : Mass => p.coeff z) (hw.step y)
  simpa only [coeff_add,add_apply,shift_coeff,coeff_zero,zero_apply] using h

theorem Kernel.not_period {n : ℕ} (hw : Kernel a b s t W) (hn : ¬3 ∣ n) (hd : Dihedral a b)
    (ha : ∀ y, a^[n] y = y) : False := by
  let V := fun y z => (W y).coeff z
  have hf : HasFiniteSupport V := hw.finite.comp (g := fun p : Mass => ⇑p.coeff) rfl
  have hs (y) : HasFiniteSupport (V y) := (W y).coeff.hasFiniteSupport
  have hz := no_rotation_kernel hn ha hd hf hs hw.coeffs
  apply hw.live
  funext y
  apply AddMonoidAlgebra.ext
  ext z
  exact congrFun (congrFun hz y) z

theorem Kernel.period (hw : Kernel b.symm b 0 t W) {y} (hy : W y ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ b^[n] y = y := by
  have hf := hw.finite.union (hw.finite.comp_of_injective b.injective)
  have mem (j : ℕ) : b^[j] y ∈ support W ∪ support (W ∘ b) := by
    induction j with
    | zero => exact .inl hy
    | succ j ih =>
      rw [iterate_succ_apply']
      by_contra hn
      let z := b^[j] y
      have h₁ : W (b z) = 0 := not_not.mp (fun h => hn (.inl h))
      have h₂ : W (b (b z)) = 0 := not_not.mp (fun h => hn (.inr h))
      have h₀ : W z ≠ 0 := ih.resolve_right (not_not.mpr h₁)
      exact h₀ (by simpa [h₁,h₂] using hw.step (b z))
  obtain ⟨i,j,hij,he⟩ := hf.exists_lt_map_eq_of_forall_mem mem
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hij.le
  rw [iterate_add_apply] at he
  exact ⟨n,by omega,b.injective.iterate i he.symm⟩

/-- Inverse rotations with a nonzero relative shift. Periodicity follows from
    finite support, not from any rational-angle assumption. -/
theorem Kernel.six {r : ℂ} (hw : Kernel b.symm b 0 t W)
    (ht : ∀ y, t y ≠ 0) (hr : ∀ y, t (b y) = r * t y) (h4 : r^4 ≠ 1) : r^6 = 1 := by
  classical
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hw.live
  obtain ⟨n,hn,hny⟩ := hw.period hy
  have ht' (i : ℕ) : t (b^[i] y) = r^i * t y := by
    induction i with
    | zero => simp
    | succ i ih => rw [iterate_succ_apply',hr,ih,pow_succ',mul_assoc]
  have he := ht' n
  rw [hny] at he
  have hpow : r^n = 1 := mul_right_cancel₀ (ht y) (he.symm.trans (one_mul _).symm)
  let w := fun i z => (W (b^[i] y)).coeff z
  apply Transport.six (w := w) _ hn hpow (ht (b y)) h4
  constructor
  · intro i; dsimp only [w]; rw [iterate_add_apply,hny]
  · have hf := hw.finite.biUnion (t := fun z => support (⇑(W z).coeff))
      (fun z _ => (W z).coeff.hasFiniteSupport)
    refine ⟨hf.toFinset,fun i z h => hf.mem_toFinset.mpr ?_⟩
    exact Set.mem_iUnion₂.mpr ⟨b^[i] y,show W (b^[i] y) ≠ 0 from fun hz =>
      h (by simp [w,hz]),h⟩
  · obtain ⟨z,hz⟩ := Finsupp.ne_iff.mp (mt coeff_eq_zero.mp hy)
    exact ⟨0,z,hz⟩
  · intro i z
    have hs := hw.coeffs (b (b^[i] y)) z
    simp only [Equiv.symm_apply_apply,Pi.zero_apply,sub_zero,hr,ht' i] at hs
    simp only [w,iterate_succ_apply',hr,mul_left_comm (r^i) r]
    rwa [add_comm ((W (b^[i] y)).coeff z)]

end RegThree

/-! Summing every third equation on a rotation orbit. -/
namespace RegThree
open Finset Function
variable {n : ℕ} {r o : ℂ} {ρ : Circle}

def Tripled (ρ : Circle) : Prop := ∀ m : ℕ, ρ^m = 1 → 3 ∣ m

theorem tripled {s t : Circle → ℂ} {W : Circle → Mass}
    (hw : Kernel (Equiv.mulRight ρ).symm (Equiv.mulRight ρ) s t W) : Tripled ρ := by
  intro m hm
  by_contra hn
  apply hw.not_period hn (.inl fun y => by
    change y*ρ*ρ⁻¹ = y*ρ⁻¹*ρ
    simp)
  intro y
  change (fun x => x * ρ⁻¹)^[m] y = y
  simp only [mul_right_iterate,inv_pow,hm,inv_one,mul_one]

theorem off_row (h3 : ¬3 ∣ n) (hρ : Tripled ρ) (i j : ℕ) :
    row n r o j ((ρ^(3*i+1) : Circle) : ℂ) = 0 := by
  let y := ((ρ^(3*i+1) : Circle) : ℂ)
  have hh : (y^n)^2 ≠ 1 := by
    intro h
    have h' : ρ^((3*i+1)*n*2) = 1 := by
      apply Circle.ext
      rw [pow_mul,pow_mul,Circle.coe_pow,Circle.coe_pow,Circle.coe_one]
      exact h
    have hd := hρ _ h'
    rw [Nat.prime_three.dvd_mul,Nat.prime_three.dvd_mul] at hd
    omega
  have hp : y^n ≠ 1 := fun h => hh (by rw [h,one_pow])
  have hm : (-y)^n ≠ 1 := by
    intro h; apply hh
    rw [← pow_mul,mul_comm,pow_mul,← neg_sq,← pow_mul,mul_comm,pow_mul,h,one_pow]
  change row n r o j y = 0
  simp [row,hit,hp,hm]

theorem orbit_sum {M : Type*} [AddCommGroup M] {m : ℕ} {F : Circle → M} {C : ℕ → M}
    (hm : ρ^(3*m) = 1)
    (he : ∀ k : ℕ, F (ρ^k) + F (ρ^k*ρ⁻¹) + F (ρ^k*ρ) = C k)
    (hz : ∀ i, C (3*i+1) = 0) : ∑ i ∈ range m, C (3*i) = 0 := by
  let g := fun i => F (ρ^(3*i)*ρ⁻¹)
  have h (i) : C (3*i) = g i - g (i+1) := by
    have ha := he (3*i+1)
    rw [hz,pow_succ,mul_inv_cancel_right] at ha
    dsimp [g]
    rw [show 3*(i+1) = 3*i+2+1 by omega,pow_succ,mul_inv_cancel_right,pow_succ,pow_succ]
    rw [← he]; abel_nf at ha ⊢
    linear_combination (norm := abel) ha
  simp_rw [h]
  rw [sum_range_sub']
  simp [g,hm]

/-- With no shift the nonnegative counts of aligned frames would have sum zero. -/
theorem concentric {m : ℕ} (hn : 5 ≤ n) (h3 : ¬3 ∣ n) (hr : IsPrimitiveRoot r n)
    (hρ : Tripled ρ) (hm : 0 < m) (hp : ρ^(3*m) = 1) (F : ℕ → Circle → Mass)
    (he : ∀ j y, F j y + F j (y*ρ⁻¹) + F j (y*ρ) = row n r o j y) : False := by
  let A := fun i : ℕ => hit n (ρ^(3*i)) (↑(ρ^(3*i) : Circle)*o)
  let B := fun i : ℕ => hit n (-↑(ρ^(3*i) : Circle)) (↑(ρ^(3*i) : Circle)*o)
  let a := ∑ i ∈ range m, A i
  let b := ∑ i ∈ range m, B i
  have h (j) : edge r j * a + opp r j * b = 0 := by
    have hs := orbit_sum (C := fun k => row n r o j (ρ^k)) (F := F j) hp
      (fun k => he j (ρ^k)) (fun i => off_row h3 hρ i j)
    simpa only [row,sum_add_distrib,← mul_sum,a,b,A,B,Circle.coe_pow] using hs
  have hz : a+b = 0 := by
    apply mul_left_cancel₀ (minor_primitive hn h3 hr).1
    rw [mul_zero,minor]
    linear_combination (opp r 1-edge r 1)*h 0 - (opp r 0-edge r 0)*h 1
  have hpos : 0 < weight (a+b) := by
    simp only [a,b,← sum_add_distrib,map_sum]
    apply sum_pos'
    · intro i _; simp only [A,B,map_add,hit]; split_ifs <;> simp
    · refine ⟨0,mem_range.mpr hm,?_⟩
      simp only [A,B,map_add,hit,mul_zero,pow_zero,Circle.coe_one,one_pow,ite_true]
      split <;> simp
  simp [hz] at hpos
end RegThree
