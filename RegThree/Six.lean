module

public import Mathlib.Data.Nat.Periodic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Order.Monoid.Prod
public import RegThree.Top
public import RegThree.Trace

@[expose] public section

noncomputable section
/-! A positive run is a full period or a positive half-period. -/
namespace RegThree
open Function
variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- A change of sign can occur only at a block boundary: each aligned block
of length `l` is nonnegative or nonpositive. -/
private theorem no_zigzag {m : ℕ → G} {i l : ℕ} (hl : 2 ≤ l)
    (h : ∀ j, j < l → 0 ≤ m (i+j))
    (hs : Periodic m l ∨ ∀ j, m (j+l) = -m j)
    (h0 : 0 < m 0) (h1 : m 1 < 0) (h2 : 0 < m 2) : False := by
  let changeAt := fun j => (0 < m j ∧ m (j+1) < 0) ∨ (m j < 0 ∧ 0 < m (j+1))
  have hp : Periodic changeAt l := by
    intro j
    unfold changeAt
    rw [show j+l+1 = j+1+l by omega]
    rcases hs with hs|hs <;> rw [hs,hs]
    simp only [neg_pos,neg_lt_zero,or_comm]
  have last (j) (hj : changeAt (i+j)) : j % l = l-1 := by
    have he : Periodic (fun a => changeAt (i+a)) l := fun a => by dsimp only; rw [← add_assoc,hp]
    have hm : changeAt (i+j%l) := (he.map_mod_nat j).symm ▸ hj
    have hk := Nat.mod_lt j (by omega : 0 < l)
    by_contra hne
    rcases hm with h'|h'
    · exact h'.2.not_ge (by rw [add_assoc]; exact h _ (by omega))
    · exact h'.1.not_ge (h _ hk)
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_right i (by omega : 0 < l))
  have hper : Periodic changeAt (i*l) := by simpa using hp.nat_mul i
  have a := last d (by rw [← hd,show i*l = 0+i*l by simp,hper]; exact .inl ⟨h0,h1⟩)
  have b := last (d+1) (by rw [← add_assoc,← hd,add_comm,hper]; exact .inr ⟨h1,h2⟩)
  rw [Nat.add_mod, a, Nat.mod_eq_of_lt (by omega : 1 < l),Nat.sub_add_cancel (by omega),Nat.mod_self] at b
  omega

variable {K : Type*} [Field K] [LinearOrder K] [IsOrderedAddMonoid K]
  {w : ℕ → K → ℤ} {r t : K} {n : ℕ}

theorem Transport.signed_run
    (hw : Transport w (fun j => r^j*t) n) (hn : 0 < n) (hr : r^n = 1)
    (h1 : r ≠ 1) (ht : 0 < t)
    (hneg : r ≠ -1) :
    ∃ i l : ℕ, 2 ≤ l ∧ (∀ j, j < l → 0 ≤ r^(i+j)*t) ∧ (r^l = 1 ∨ r^l = -1) := by
  obtain ⟨x,hx,h,hrise⟩ := hw.tops hn (by simpa using ht)
  let c := fun j : ℕ => r^j*t/(r-1)
  have hc : Periodic c n := fun j => by simp [c,pow_add,hr]
  have hm (j : ℕ) : r^j*t = c (j+1)-c j := by
    have hu := sub_ne_zero.mpr h1
    dsimp [c]; rw [← sub_div,← sub_mul,pow_succ,← mul_sub_one,mul_right_comm, mul_div_cancel_right₀ _ hu]
  obtain ⟨i,l,b,hl,hb,he,hbpos,hs⟩ := h.run hn hx hrise (h.tie hn hx hc hm)
  have hnr : r ≠ 0 := by intro e; simp [e,zero_pow hn.ne'] at hr
  let p := fun j : ℕ => r^(i+j)*t/(1+r)
  have hnz : 1+r ≠ 0 := by rw [add_comm]; exact mt eq_neg_of_add_eq_zero_left hneg
  have hsum (j) (hj : j < l) : p j + p (j+1) = b j + b (j+1) := by
    rw [← hs j hj]
    dsimp [p]; rw [← add_div,← add_assoc,pow_succ,mul_right_comm _ r t,
      ← mul_one_add,mul_div_cancel_right₀ _ hnz]
  have hp : p l = p 0 * r^l := by
    simp only [p,pow_add,pow_zero,mul_one]; rw [mul_right_comm (r^i),mul_div_right_comm]
  have hpn : p 0 ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero _ hnr) ht.ne') hnz
  have ends : r^l = 1 ∨ r^l = -1 := by
    rcases run_ends hb he hsum with h|h
    · exact .inl (mul_left_cancel₀ hpn (hp.symm.trans (h.trans (mul_one _).symm)))
    · exact .inr (mul_left_cancel₀ hpn (hp.symm.trans (h.trans (mul_neg_one _).symm)))
  have hlen : 2 ≤ l := by
    by_contra! h
    rw [show l = 1 by omega,pow_one] at ends
    exact ends.elim h1 hneg
  refine ⟨i,l,hlen,fun j hj => ?_,ends⟩
  rw [hs j hj]; exact add_nonneg (hbpos j hj.le) (hbpos _ hj)

/-- No translation-invariant order can give the first three shifts signs +,−,+. -/
theorem Transport.no_zigzag (hw : Transport w (fun j => r^j*t) n)
    (hn : 0 < n) (hr : r^n = 1) (h1 : r ≠ 1) (hneg : r ≠ -1)
    (ht : 0 < t) (ha : r*t < 0) (hb : 0 < r^2*t) : False := by
  obtain ⟨i,l,hl,hpos,ends⟩ := hw.signed_run hn hr h1 ht hneg
  refine RegThree.no_zigzag (m := fun j => r^j*t) hl hpos ?_ (by simpa using ht) (by simpa using ha) hb
  rcases ends with h|h
  · exact .inl fun j => by simp [pow_add,h]
  · exact .inr fun j => by simp [pow_add,h]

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

/-- If the real part is irrational, a rational functional vanishing on 1 gives
`+ − +` in a lexicographic order. This is incompatible with finite support. -/
theorem Transport.six (hw : Transport w (fun j => r^j*t) n) (hn : 0 < n)
    (hr : r^n = 1) (ht : t ≠ 0) (h4 : r^4 ≠ 1) : r^6 = 1 := by
  by_contra h6
  have h1 : r ≠ 1 := by intro h; simp [h] at h6
  have hneg : r ≠ -1 := by intro h; norm_num [h] at h6
  have hnr : r ≠ 0 := by intro h; simp [h,zero_pow hn.ne'] at hr
  have hirr : r.re ∉ Submodule.span ℚ ({1} : Set ℝ) := by
    intro h
    obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp h
    rw [Rat.smul_def,mul_one] at hq
    exact h6 (rational_root hn hr hq h4)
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
