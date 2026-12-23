module

public import OddFour.Neighbors

@[expose] public section

/-! `finite.md` lines 43–53. Uniform angular separation. Instead of choosing
an explicit arcsine cutoff, take the minimum slack on the compact space of
pairs of separated unit directions. -/
noncomputable section
open Complex Set
open scoped ComplexConjugate
namespace OddFour
variable {n : ℕ}

theorem root_bound (hn : 5 ≤ n) (ho : Odd n) {w : ℂ} (hw : w ^ n = 1) (hne : w ≠ 1) :
    w.re ∈ Icc (-Real.cos (alpha n)) (Real.cos (2 * alpha n)) := by
  have hp : 0 < n := by omega
  refine ⟨left_bound hn ho (subset_convexHull ℝ _ (root_vertex hp hw)),?_⟩
  let _ : NeZero n := ⟨hp.ne'⟩
  obtain ⟨i,hi,he⟩ := (isPrimitiveRoot_exp n hp.ne').eq_pow_of_pow_eq_one hw
  change root n ^ i = w at he
  obtain ⟨k,hk,hk',he'⟩ := fold_root hn ⟨i,hi⟩
  have hi' : 0 < i := Nat.pos_of_ne_zero (fun h => hne (by rw [← he,h,pow_zero]))
  have hl : (1 : ℝ) ≤ k := by exact_mod_cast hk' hi'
  have hu : 2*(k : ℝ) ≤ n := by exact_mod_cast hk
  have hd : (0 : ℝ) < n := by exact_mod_cast hp
  rw [← he,show (root n ^ i).re = _ from he']
  apply Real.cos_le_cos_of_nonneg_of_le_pi (by have := (alpha_bounds hn).1; positivity)
  · apply (div_le_iff₀ hd).mpr; nlinarith [Real.pi_pos]
  · unfold alpha
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hd.le

theorem unit_sq {z : ℂ} (hz : ‖z‖ = 1) : z.re^2 + z.im^2 = 1 := by
  simpa [normSq_apply, sq] using (show normSq z = 1 by rw [normSq_eq_norm_sq,hz,one_pow])

theorem in_cone (hn : 5 ≤ n) {z : ℂ} (hz : ‖z‖ = 1) (ha : 0 ≤ z.im)
    (hb : 0 ≤ (rot n * z).im) : Real.cos (alpha n) ≤ z.re := by
  rw [mul_im,(rot_parts hn).1,(rot_parts hn).2] at hb
  have hc := cos_pos hn
  have hs := sin_pos hn
  have h : Real.cos (alpha n) * z.im ≤ Real.sin (alpha n) * z.re := by linarith
  have hh := pow_le_pow_left₀ (mul_nonneg hc.le ha) h 2
  have hx := nonneg_of_mul_nonneg_right ((mul_nonneg hc.le ha).trans h) hs
  have hh' : Real.cos (alpha n)^2 ≤ z.re^2 := by
    nlinarith only [hh,congrArg (· * Real.cos (alpha n)^2) (unit_sq hz),
      congrArg (· * z.re^2) (Real.sin_sq_add_cos_sq (alpha n))]
  exact le_of_sq_le_sq hh' hx

def slack (n : ℕ) (u : ℂ) := max (-u.im) (-(rot n * u).im)

def margin (n : ℕ) (p : ℂ × ℂ) :=
  min (max |p.1.im| |p.2.im|) (max (slack n p.1) (slack n p.2))

theorem margin_pos (hn : 5 ≤ n) {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : (u * conj v).re ∈ Icc (-Real.cos (alpha n)) (Real.cos (2 * alpha n))) :
    0 < margin n (u,v) := by
  rw [mem_Icc,mul_re,conj_re,conj_im,Real.cos_two_mul] at h
  have hc := cos_pos hn
  have hc' : Real.cos (alpha n)^2 < 1 := by
    linarith only [Real.sin_sq_add_cos_sq (alpha n),sq_pos_of_pos (sin_pos hn)]
  apply lt_min
  · change 0 < max |u.im| |v.im|
    by_contra! he
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp he
    rw [abs_nonpos_iff] at h₁ h₂
    have on_axis {z : ℂ} (hz : ‖z‖ = 1) (he : z.im = 0) : z.re^2 = 1 := by
      simpa only [he,zero_pow (by decide : 2 ≠ 0),add_zero] using unit_sq hz
    rw [h₁,h₂,zero_mul,sub_zero] at h
    have heq : (u.re * v.re)^2 = 1 := by rw [mul_pow,on_axis hu h₁,on_axis hv h₂,one_mul]
    have ha : -1 < u.re * v.re := lt_of_lt_of_le (neg_lt_neg (lt_of_not_ge fun ht =>
      hc'.not_ge (one_le_pow₀ ht))) h.1
    have hb : u.re * v.re < 1 := h.2.trans_lt (by linarith only [hc'])
    exact heq.not_lt (by nlinarith only [mul_pos (sub_pos.mpr hb) (sub_pos.mpr ha)])
  · change 0 < max (slack n u) (slack n v)
    by_contra! he
    simp only [slack,max_le_iff,neg_nonpos] at he
    have hx := mul_le_mul (in_cone hn hu he.1.1 he.1.2) (in_cone hn hv he.2.1 he.2.2)
      hc.le (hc.le.trans (in_cone hn hu he.1.1 he.1.2))
    linarith only [h.2,hx,hc',mul_nonneg he.1.1 he.2.1]

theorem uniform_margin (hn : 5 ≤ n) : ∃ ε : ℝ, 0 < ε ∧ ∀ u v : ℂ, ‖u‖ = 1 → ‖v‖ = 1 →
    (u * conj v).re ∈ Icc (-Real.cos (alpha n)) (Real.cos (2 * alpha n)) → ε ≤ margin n (u,v) := by
  let f (p : ℂ × ℂ) := (p.1 * conj p.2).re
  have hc := ((isCompact_sphere (0 : ℂ) 1).prod (isCompact_sphere (0 : ℂ) 1)).inter_right
    (isClosed_Icc (a := -Real.cos (alpha n)) (b := Real.cos (2 * alpha n)) |>.preimage
      (show Continuous f by unfold f; fun_prop))
  have hp : Continuous (margin n) := by unfold margin slack; fun_prop
  obtain ⟨ε,he,hh⟩ := hc.exists_forall_le' hp.continuousOn (a := 0) (by
    rintro ⟨u,v⟩ ⟨⟨hu,hv⟩,h⟩
    apply margin_pos hn _ _ h
    · simpa [Metric.mem_sphere] using hu
    · simpa [Metric.mem_sphere] using hv)
  exact ⟨ε,he,fun u v hu hv h => hh (u,v) ⟨⟨by simpa [Metric.mem_sphere],by simpa [Metric.mem_sphere]⟩,h⟩⟩

end OddFour
