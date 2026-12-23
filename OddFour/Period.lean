module

public import OddFour.Colour
public import OddFour.Grid

@[expose] public section

/-! The linear parts form a finite dihedral group. Thus on the closed unit
polygon an orbit either returns at a fixed time or leaves at a fixed time.
This gives the finite affine colouring without locating the rotation centre. -/
noncomputable section
open Complex Pentagon
open scoped Classical
namespace OddFour
variable {n M : ℕ} {g : Rigid} {a : ℂ}

theorem translation_pow (g : Rigid) (h : ∀ z, act g z = z+a) (k : ℕ) (z : ℂ) :
    act (g^k) z = z + k • a := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',act_mul,h,ih,add_assoc,succ_nsmul]

/-- Two powers have the same linear part. Cancel the earlier one on the right.
This works without distinguishing rotations, reflections and translations. -/
theorem Parameters.eventual_translation (P : Parameters n M) (hg : g ∈ motionGroup n M) :
    ∃ k : ℕ, 0 < k ∧ ∃ a : ℂ, ∀ z, act (g^k) z = z+a := by
  choose d _ hd using fun i : ℕ => P.parallel_word ((motionGroup n M).pow_mem hg i)
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite d
  wlog h : i < j generalizing i j
  · exact this j i hij.symm he.symm (lt_of_le_of_ne (not_lt.mp h) hij.symm)
  refine ⟨j-i,Nat.sub_pos_of_lt h,act (g^(j-i)) 0,fun z => sub_eq_iff_eq_add.mp ?_⟩
  have equal (x y : ℂ) : act (g^j) x - act (g^j) y = act (g^i) x - act (g^i) y := by
    have e := hd i y 0 (x-y)
    rw [he] at e
    simpa only [add_sub_cancel] using (hd j y 0 (x-y)).trans e.symm
  have eq := equal (act (g^i)⁻¹ z) (act (g^i)⁻¹ 0)
  rw [← Nat.sub_add_cancel h.le, pow_add] at eq
  simpa only [act_mul,act_inv',sub_zero] using eq

theorem Parameters.return_or_exit (P : Parameters n M) (hg : g ∈ motionGroup n M) :
    ∃ k : ℕ, 0 < k ∧ ∀ z ∈ body n, act (g^k) z ∈ body n → act (g^k) z = z := by
  obtain ⟨k,hk,a,he⟩ := P.eventual_translation hg
  by_cases h : a = 0
  · exact ⟨k,hk,fun z _ _ => by rw [he,h,add_zero]⟩
  obtain ⟨l,hl⟩ := exists_nat_gt (2/‖a‖)
  have ha := norm_pos_iff.mpr h
  have hl' : 0 < l := by exact_mod_cast (show (0 : ℝ) < l from lt_trans (by positivity) hl)
  rw [div_lt_iff₀ ha] at hl
  refine ⟨k*l,Nat.mul_pos hk hl',?_⟩
  intro z hz hw
  have h₁ := norm_sub_le (act (g^(k*l)) z) z
  have h₂ := h₁.trans (add_le_add (body_size hw) (body_size hz))
  rw [pow_mul,translation_pow _ he,add_sub_cancel_left,nsmul_eq_mul,norm_mul,Complex.norm_natCast] at h₂
  exact (hl.not_ge (h₂.trans_eq one_add_one_eq_two)).elim

variable {ι : Type}

theorem Parameters.three_colours (P : Parameters n M) (hg : g ∈ motionGroup n M) :
    ∃ p : Fin 3 → ℂ → Prop, (∀ i, Rule (p i)) ∧ (∀ z, ∃ i, p i z) ∧
      ∀ i z, z ∈ body n → p i z → p i (act g z) → act g z = z := by
  obtain ⟨k,hk,hret⟩ := P.return_or_exit hg
  have he (j : ℕ) (z : ℂ) : act (g^j) z = (act g)^[j] z := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ',act_mul,ih,Function.iterate_succ_apply']
  exact three_colours_of_return P.body_rule (act_flat hg) hk (by simpa only [he] using hret)

/-- Refine the three-way partitions, not the complete itineraries. -/
theorem Parameters.colours (P : Parameters n M) [Finite ι] (f : ι → Rigid)
    (hf : ∀ i, f i ∈ motionGroup n M) : ∃ s : Finset (ℂ → Prop), (∀ p ∈ s, Rule p) ∧
    (∀ z, ∃ p ∈ s, p z) ∧ ∀ p ∈ s, ∀ z ∈ body n, p z → ∀ i, p (act (f i) z) → act (f i) z = z := by
  choose p hp hc hs using fun i => P.three_colours (hf i)
  let cell (a : ι → Fin 3) (z : ℂ) := ∀ i, p i (a i) z
  refine ⟨(Set.finite_range cell).toFinset,?_,?_,?_⟩
  · intro q h
    obtain ⟨a,rfl⟩ := (Set.finite_range cell).mem_toFinset.mp h
    exact Rule.every fun i => hp i (a i)
  · intro z
    choose a ha using fun i => hc i z
    exact ⟨cell a,(Set.finite_range cell).mem_toFinset.mpr ⟨a,rfl⟩,ha⟩
  intro q h z hz he i he'
  obtain ⟨a,rfl⟩ := (Set.finite_range cell).mem_toFinset.mp h
  exact hs i _ z hz (he i) (he' i)
end OddFour
