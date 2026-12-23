import Mathlib.Data.Nat.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Order.Monoid.Prod
import RegThree.Top
import RegThree.Trace

noncomputable section
/-! A positive run is a full period or a positive half-period. -/
namespace RegThree
open Function
variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

private theorem no_zigzag {m : ℕ → G} {i l : ℕ} (hl : 2 ≤ l)
    (h : ∀ j, j < l → 0 < m (i+j))
    (hs : Periodic m l ∨ ∀ j, m (j+l) = -m j)
    (h0 : 0 < m 0) (h1 : m 1 < 0) (h2 : 0 < m 2) : False := by
  have hp : Periodic m (l+l) := by
    intro j; rw [← add_assoc]
    rcases hs with hs|hs <;> rw [hs,hs]; simp
  let d := i*(l+l)-i
  let k := d % (l+l)
  have hk : k < l+l := Nat.mod_lt _ (by omega)
  have he (r : ℕ) : m (i+k+r) = m r := by
    have hh : Periodic (fun j => m (i+j+r)) (l+l) := fun j => by
      dsimp; rw [show i+(j+(l+l))+r = i+j+r+(l+l) by omega,hp]
    have hp' : Periodic m (i*(l+l)) := by simpa using hp.nat_mul i
    have hi : i ≤ i*(l+l) := Nat.le_mul_of_pos_right _ (by omega)
    exact (hh.map_mod_nat d).trans (by dsimp [d]; rw [Nat.add_sub_of_le hi,add_comm,hp'])
  have hpos : k < l := by
    by_contra! hkl
    have ht := h (k-l) (by omega)
    rw [← he 0, add_zero, show i+k = i+(k-l)+l by omega] at h0
    rcases hs with hs|hs
    · rw [← he 1, show i+k+1 = i+(k-l+1)+l by omega,hs] at h1
      by_cases hh : k-l+1 = l
      · rw [hh,hs] at h1; exact (h 0 (by omega)).not_ge h1.le
      · exact (h _ (by omega : k-l+1 < l)).not_ge h1.le
    · rw [hs,neg_pos] at h0; exact h0.not_ge ht.le
  rw [← he 1, add_assoc] at h1
  have heq : k+1 = l := by
    by_contra hne; exact (h _ (by omega : k+1 < l)).not_ge h1.le
  rw [heq] at h1
  rcases hs with hs|hs
  · rw [hs] at h1; exact (h 0 (by omega)).not_ge h1.le
  · rw [← he 2,show i+k+2 = i+1+l by omega,hs,neg_pos] at h2
    exact h2.not_ge (h 1 (by omega)).le

variable {K : Type*} [Field K] [LinearOrder K] [IsOrderedAddMonoid K]
  {w : ℕ → K → ℤ} {r t : K} {n : ℕ}

theorem Transport.signed_run
    (hw : Transport w (fun j => r^j*t) n) (hn : 0 < n) (hr : r^n = 1)
    (h1 : r ≠ 1) (ht : 0 < t) :
    ∃ (i l : ℕ) (b : ℕ → K), 2 < l ∧ b 0 = 0 ∧ b l = 0 ∧
      (∀ j, j < l → 0 < r^(i+j)*t) ∧
      ∀ j, j < l → r^(i+j)*t = b j + b (j+1) := by
  obtain ⟨x,hx,h,hrise⟩ := hw.tops hn (by simpa using ht)
  let c := fun j : ℕ => r^j*t/(r-1)
  have hc : Periodic c n := fun j => by simp [c,pow_add,hr]
  have hm (j : ℕ) : r^j*t = c (j+1)-c j := by
    have hu := sub_ne_zero.mpr h1
    dsimp [c]; rw [← sub_div,← sub_mul,pow_succ,← mul_sub_one,mul_right_comm, mul_div_cancel_right₀ _ hu]
  obtain ⟨i,l,b,hl,hb,he,hp,hs⟩ := h.run hn hx hrise (h.tie hn hx hc hm)
  have hnr : r ≠ 0 := by intro e; simp [e,zero_pow hn.ne'] at hr
  have hne (j : ℕ) : r^j*t ≠ 0 := mul_ne_zero (pow_ne_zero _ hnr) ht.ne'
  have hlen : 2 < l := by
    by_contra! hle
    have e := hs 0 hl
    rcases (show l = 1 ∨ l = 2 by omega) with e'|e' <;> subst l
    · exact hne i (by simpa [hb,he] using e)
    · have e1 := hs 1 (by decide)
      have hsame : r^i*t = r^(i+1)*t := by
        simp only [zero_add,hb,he,add_zero] at e e1
        exact e.trans e1.symm
      rw [pow_succ, mul_right_comm (r^i)] at hsame
      exact h1 (mul_left_cancel₀ (hne i) (hsame.symm.trans (mul_one _).symm))
  refine ⟨i,l,b,hlen,hb,he,?_,hs⟩
  intro j hj
  have hnn (a : ℕ) (ha : a ≤ l) : 0 ≤ b a := by
    by_cases h₀ : a = 0
    · rw [h₀,hb]
    by_cases h₁ : a = l
    · rw [h₁,he]
    exact (hp a (by omega) (by omega)).le
  exact lt_of_le_of_ne (by rw [hs j hj]; exact add_nonneg (hnn j hj.le) (hnn _ hj)) (hne _).symm

/-- No translation-invariant order can give the first three shifts signs +,−,+. -/
theorem Transport.no_zigzag (hw : Transport w (fun j => r^j*t) n)
    (hn : 0 < n) (hr : r^n = 1) (h1 : r ≠ 1) (hneg : r ≠ -1)
    (ht : 0 < t) (ha : r*t < 0) (hb : 0 < r^2*t) : False := by
  obtain ⟨i,l,b,hl,h0,he,hpos,hs⟩ := hw.signed_run hn hr h1 ht
  let p := fun j : ℕ => r^(i+j)*t/(1+r)
  have hnz : 1+r ≠ 0 := by rw [add_comm]; exact mt eq_neg_of_add_eq_zero_left hneg
  have hsum (j) (hj : j < l) : p j + p (j+1) = b j + b (j+1) := by
    rw [← hs j hj]
    dsimp [p]; rw [← add_div,← add_assoc,pow_succ,mul_right_comm _ r t,
      ← mul_one_add,mul_div_cancel_right₀ _ hnz]
  have hp : p l = p 0 * r^l := by
    simp only [p,pow_add,pow_zero,mul_one]; rw [mul_right_comm (r^i),mul_div_right_comm]
  have hpn : p 0 ≠ 0 := div_ne_zero (hpos 0 (by omega)).ne' hnz
  refine RegThree.no_zigzag (m := fun j => r^j*t) (by omega : 2 ≤ l) hpos ?_
    (by simpa using ht) (by simpa using ha) hb
  rcases run_ends h0 he hsum with h|h
  · have hrl := mul_left_cancel₀ hpn (hp.symm.trans (h.trans (mul_one _).symm))
    exact .inl fun j => by simp [pow_add,hrl]
  · have hrl := mul_left_cancel₀ hpn (hp.symm.trans (h.trans (mul_neg_one _).symm))
    exact .inr fun j => by simp [pow_add,hrl]

end RegThree

/-! Finite-support transport needs only sixth roots, with no determinant expansion. -/
namespace RegThree
open Complex

private def key (a : ℂ) (f : ℝ →ₗ[ℚ] ℚ) (z : ℂ) : ℚ ×ₗ ℝ ×ₗ ℝ :=
  toLex (f (z/a).re, toLex (-(z/a).re, (z/a).im))

@[instance_reducible] private def byKey {a : ℂ} (ha : a ≠ 0) (f : ℝ →ₗ[ℚ] ℚ) : LinearOrder ℂ :=
  LinearOrder.lift' (key a f) fun x y h => by
    simp only [key,Equiv.apply_eq_iff_eq,Prod.mk.injEq,neg_inj] at h
    exact (div_left_inj₀ ha).mp (Complex.ext h.2.1 h.2.2)

private theorem ordered {a : ℂ} (ha : a ≠ 0) (f : ℝ →ₗ[ℚ] ℚ) :
    let := byKey ha f; IsOrderedAddMonoid ℂ := by
  let := byKey ha f
  apply Function.Injective.isOrderedAddMonoid (key a f) _ (fun {_ _} => Iff.rfl)
  intro x y
  simp only [key,add_div,add_re,add_im,map_add,neg_add]
  rfl

variable {w : ℕ → ℂ → ℤ} {r t : ℂ} {n : ℕ}

private theorem not_quarter (hw : Transport w (fun j => r^j*t) n)
    (hn : 0 < n) (hr : r^n = 1) (h1 : r ≠ 1) (ht : t ≠ 0) (hq : r^2 = -1) : False := by
  let := byKey (neg_ne_zero.mpr ht) 0
  let := ordered (neg_ne_zero.mpr ht) 0
  have hp : 0 < t := by
    change key (-t) 0 0 < key (-t) 0 t
    simp [key,Prod.Lex.toLex_lt_toLex,div_neg,div_self ht]
  obtain ⟨i,l,_,hl,_,_,hh,_⟩ := hw.signed_run hn hr h1 hp
  have h := hh 2 hl
  rw [pow_add,hq,mul_neg_one,neg_mul,neg_pos] at h
  exact h.not_ge (hh 0 (by omega)).le

/-- If the real part is irrational, a rational functional vanishing on 1 gives
`+ − +` in a lexicographic order. This is incompatible with finite support. -/
theorem Transport.six (hw : Transport w (fun j => r^j*t) n) (hn : 0 < n)
    (hr : r^n = 1) (ht : t ≠ 0) : r^6 = 1 := by
  by_contra h6
  have h1 : r ≠ 1 := by intro h; simp [h] at h6
  have hneg : r ≠ -1 := by intro h; norm_num [h] at h6
  have hnr : r ≠ 0 := by intro h; simp [h,zero_pow hn.ne'] at hr
  have hirr : r.re ∉ Submodule.span ℚ ({1} : Set ℝ) := by
    intro h
    obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp h
    rw [Rat.smul_def,mul_one] at hq
    exact not_quarter hw hn hr h1 ht ((rational_root hn hr hq).resolve_left h6)
  obtain ⟨g,hg,hk⟩ := Submodule.exists_le_ker_of_notMem hirr
  have hg1 : g 1 = 0 := hk (Submodule.subset_span (Set.mem_singleton _))
  obtain ⟨f,hf,hf1⟩ : ∃ f : ℝ →ₗ[ℚ] ℚ, 0 < f r.re ∧ f 1 = 0 := by
    rcases hg.lt_or_gt with h|h
    · exact ⟨-g,neg_pos.mpr h,by simp [hg1]⟩
    · exact ⟨g,h,hg1⟩
  have ha := mul_ne_zero hnr ht
  let := byKey ha f
  let := ordered ha f
  have pos (z : ℂ) (hz : (z/(r*t)).re = r.re) : 0 < z := by
    change key (r*t) f 0 < key (r*t) f z
    exact Prod.Lex.left _ _ (by simpa [hz] using hf : f (0/(r*t)).re < f (z/(r*t)).re)
  apply hw.no_zigzag hn hr h1 hneg
  · apply pos
    rw [show t/(r*t) = r⁻¹ by field_simp,inv_eq_conj (norm_eq_one_of_pow_eq_one hr hn.ne'),conj_re]
  · change key (r*t) f (r*t) < key (r*t) f 0
    simp [key,Prod.Lex.toLex_lt_toLex,div_self ha,hf1]
  · apply pos
    rw [show r^2*t/(r*t) = r by field_simp]

end RegThree
