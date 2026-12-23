module

public import OddFour.Separation

@[expose] public section

/-! `finite.md` lines 40–53 and 72–80. The cut is polygonal, invariant under
G, and its radius in the unscaled coordinates is bounded independently of M. -/
noncomputable section
open Complex Set Pentagon
open scoped ComplexConjugate
namespace OddFour
variable {n M : ℕ} {z w u : ℂ} {K : ℝ}

theorem inner_size (hn : 5 ≤ n) (ho : Odd n) : ∃ b : ℝ, 0 < b ∧ ∀ z : ℂ, ‖z‖ ≤ b → z ∈ body n := by
  have hc := cos_pos hn
  have hs := sin_pos hn
  refine ⟨min (Real.cos (alpha n)) (Real.sin (alpha n) / 4),by positivity,?_⟩
  intro z h
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp h
  obtain ⟨hx,hx'⟩ := abs_le.mp (abs_re_le_norm z)
  have hy := abs_im_le_norm z
  apply wedge_mem hn ho (by linarith) (by linarith [Real.sin_le_one (alpha n)])
  have h₃ := Real.cos_le_one (alpha n)
  have h₄ := Real.sin_le_one (alpha n)
  nlinarith [abs_nonneg z.im]

theorem body_size (hz : z ∈ body n) : ‖z‖ ≤ 1 := by
  have h : polygon n ⊆ Metric.closedBall (0 : Plane) 1 := by
    refine convexHull_min ?_ (convex_closedBall _ _)
    rintro _ ⟨i,rfl⟩
    rw [vertex_root,Metric.mem_closedBall,dist_zero_right,LinearIsometryEquiv.norm_map,norm_pow]
    have he : ‖root n‖ = 1 := (isPrimitiveRoot_exp n i.pos.ne').norm'_eq_one i.pos.ne'
    simp [he]
  simpa [Metric.mem_closedBall] using h hz

def circle (n M : ℕ) (z w : ℂ) := ∃ a : ℂ, a^n = 1 ∧ w - pivot n M = a * (z - pivot n M)

def outside (n M : ℕ) (K : ℝ) (z : ℂ) := ((M : ℝ)/K) • (z - pivot n M) ∉ body n

def radius (n M : ℕ) (z : ℂ) := ‖z - pivot n M‖

theorem circle.refl (z : ℂ) : circle n M z z := ⟨1,one_pow _,by rw [one_mul]⟩

theorem circle.trans (h : circle n M z w) (h' : circle n M w u) : circle n M z u := by
  obtain ⟨a,ha,ea⟩ := h
  obtain ⟨b,hb,eb⟩ := h'
  exact ⟨b*a,by rw [mul_pow,ha,hb,one_mul],by rw [eb,ea,mul_assoc]⟩

theorem circle.symm (h : circle n M z w) (hn : 0 < n) : circle n M w z := by
  obtain ⟨a,ha,ea⟩ := h
  have hne : a ≠ 0 := fun he => by rw [he,zero_pow hn.ne'] at ha; exact zero_ne_one ha
  exact ⟨a⁻¹,by rw [inv_pow,ha,inv_one],by rw [ea,inv_mul_cancel_left₀ hne]⟩

theorem circle.norm_eq (h : circle n M z w) (hn : 0 < n) : radius n M w = radius n M z := by
  obtain ⟨a,ha,ea⟩ := h
  have he : ‖a‖ = 1 := (pow_left_inj₀ (norm_nonneg a) zero_le_one hn.ne').mp
    (by rw [← norm_pow,ha,norm_one,one_pow])
  rw [radius,radius,ea,norm_mul,he,one_mul]

namespace Parameters
variable (P : Parameters n M)
include P

theorem npos : 0 < n := by have := P.large; omega

theorem circle_go (z : ℂ) : circle n M z (go n M z) :=
  ⟨rot n,P.prim.pow_eq_one,by rw [go,add_sub_cancel_left]⟩

theorem circle_back (z : ℂ) : circle n M z (back n M z) :=
  ⟨(rot n)⁻¹,by rw [inv_pow,P.prim.pow_eq_one,inv_one],by rw [back,add_sub_cancel_left]⟩

theorem circle_iff : circle n M z w ↔ ∃ i : Fin n,
    w = pivot n M + rot n ^ i.val * (z - pivot n M) := by
  let _ : NeZero n := ⟨P.npos.ne'⟩
  constructor
  · rintro ⟨a,ha,ea⟩
    obtain ⟨i,hi,rfl⟩ := P.prim.eq_pow_of_pow_eq_one ha
    exact ⟨⟨i,hi⟩,by rw [← ea,add_sub_cancel]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,by rw [← pow_mul,Nat.mul_comm,pow_mul,P.prim.pow_eq_one,one_pow],
      add_sub_cancel_left _ _⟩

theorem body_mul_root {a : ℂ} (h : a ^ n = 1) (hz : z ∈ body n) : a * z ∈ body n := by
  let _ : NeZero n := ⟨P.npos.ne'⟩
  obtain ⟨i,_,rfl⟩ := P.prim.eq_pow_of_pow_eq_one h
  clear * - i hz P
  induction i with
  | zero => simpa
  | succ i ih => rw [pow_succ',mul_assoc]; exact mul_rot_mem ih P.large P.odd

theorem outer_transfer (hz : outside n M K z) (h : circle n M z w) : outside n M K w := by
  obtain ⟨a,ha,he⟩ := h.symm P.npos
  intro hw
  apply hz
  rw [he,← mul_smul_comm]
  exact P.body_mul_root ha hw

theorem inner_radius (hk : 0 < K) (hz : ¬outside n M K z) : M * radius n M z ≤ K := by
  have hm := P.pos
  have h := body_size (not_not.mp hz : ((M : ℝ)/K) • (z - pivot n M) ∈ body n)
  rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div,div_le_iff₀ hk,one_mul] at h
  exact h

theorem height_bound : height n M * M ≤ 1 := by
  have h : (0 : ℝ) < M := by exact_mod_cast P.pos
  unfold height
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith [Real.sin_le_one (alpha n)]

theorem pivot_bound : ‖pivot n M‖ * M ≤ 1 := by
  have h : (0 : ℝ) < M := by exact_mod_cast P.pos
  rw [pivot,norm_div,norm_mul,Complex.norm_natCast,show ‖(4 : ℂ)‖ = 4 by norm_num,
    div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have he := norm_add_le (1 : ℂ) (rot n)
  rw [norm_one,norm_rot] at he
  nlinarith

theorem inner_bound (hk : 0 < K) (hz : ¬outside n M K z) : ‖z‖ * M ≤ K + 1 := by
  have hm := P.pos
  have h := P.inner_radius hk hz
  unfold radius at h
  have hh := norm_add_le (z - pivot n M) (pivot n M)
  rw [sub_add_cancel] at hh
  nlinarith [P.pivot_bound, mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) M)]

end Parameters
end OddFour
