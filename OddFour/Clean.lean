module

public import OddFour.OuterRules
public import OddFour.Orbit

@[expose] public section

/-! Generic-orbit reasoning with a finite, extensible list of exceptional lines.
`∀ᶠ` here is not an almost-everywhere or a measurable-selection argument. -/
noncomputable section
open Complex Set Filter Pentagon
open scoped ComplexConjugate
namespace OddFour
variable {n M : ℕ}

def clean (n M : ℕ) : Filter ℂ where
  sets := {s | ∃ (ι : Type) (_ : Finite ι) (L : ι → Plane × Plane),
    (∀ i, (L i).1 ≠ (L i).2) ∧ ∀ z, Generic (motionGroup n M) L (complexToPlane z) → z ∈ s}
  univ_sets := ⟨Empty,inferInstance,Empty.elim,by simp,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro s t ⟨ι,hi,L,hL,h⟩ hst
    exact ⟨ι,hi,L,hL,fun z hz => hst (h z hz)⟩
  inter_sets := by
    rintro s t ⟨ι,hi,L,hL,h⟩ ⟨κ,hk,K,hK,k⟩
    refine ⟨ι ⊕ κ,inferInstance,Sum.elim L K,Sum.rec hL hK,?_⟩
    intro z hz
    exact ⟨h z fun g hg => ⟨(hz g hg).1,fun i => (hz g hg).2 (.inl i)⟩,
      k z fun g hg => ⟨(hz g hg).1,fun i => (hz g hg).2 (.inr i)⟩⟩

theorem clean_map {u : ℂ → ℂ} {g : Plane ≃ᵢ Plane} (hg : g ∈ motionGroup n M)
    (he : ∀ z, g (complexToPlane z) = complexToPlane (u z)) :
    Tendsto u (clean n M) (clean n M) := by
  rintro s ⟨ι,hi,L,hL,h⟩
  exact ⟨ι,hi,L,hL,fun z hz => h (u z) (by rw [← he]; exact hz.map hg)⟩

theorem clean_conj : Tendsto (fun z => conj z) (clean n M) (clean n M) :=
  clean_map (Parameters.reflect_mem n M) reflect_complex

theorem clean_go : Tendsto (go n M) (clean n M) (clean n M) :=
  clean_map (Parameters.turn_mem n M) (turn_complex _ _)

theorem clean_back : Tendsto (back n M) (clean n M) (clean n M) :=
  clean_map ((motionGroup n M).inv_mem (Parameters.turn_mem n M)) (turn_back _ _)

theorem clean_form {f : ℂ → ℝ} (hf : Form f) (hne : ∃ z, f z ≠ 0) :
    ∀ᶠ z in clean n M, f z ≠ 0 := by
  by_cases hp : ∃ z, f z = 0
  · obtain ⟨p,hp⟩ := hp
    obtain ⟨a,b,c,he⟩ := hf
    obtain ⟨q,hq⟩ := hne
    let u := complexToPlane p
    let v := u + !₂[b,-a]
    have huv : u ≠ v := by
      intro h
      have h₁ : b = 0 := congrArg (fun t : Plane => t 0) (left_eq_add.mp h)
      have h₂ : -a = 0 := congrArg (fun t : Plane => t 1) (left_eq_add.mp h)
      apply hq
      simpa [he,h₁,neg_eq_zero.mp h₂] using hp
    refine ⟨Unit,inferInstance,fun _ => (u,v),fun _ => huv,?_⟩
    intro z hz h
    apply (hz 1 (Subgroup.one_mem _)).2 ()
    change planeSide u v (complexToPlane z) = 0
    simp only [planeSide,planeDet,v,u,add_sub_cancel_left,plane_sub_apply,plane_vec_zero,
      plane_vec_one,complexToPlane_apply_zero,complexToPlane_apply_one]
    rw [he] at hp h
    linear_combination h - hp
  exact Eventually.of_forall (not_exists.mp hp)

theorem clean_im : ∀ᶠ z in clean n M, z.im ≠ 0 := clean_form Form.im ⟨I,by simp⟩

theorem clean_mul {a : ℂ} (ha : a ≠ 0) (b : ℝ) :
    ∀ᶠ z in clean n M, (a*z).re ≠ b ∧ (a*z).im ≠ b := by
  simp only [← sub_ne_zero (a := _) (b := b)]
  have hf := Flat.id.mul a
  refine (clean_form (hf.1.sub (.const b)) ⟨a⁻¹ * (b+1 : ℂ),?_⟩).and
    (clean_form (hf.2.sub (.const b)) ⟨a⁻¹ * ((b+1 : ℂ)*I),?_⟩)
  all_goals simp [mul_inv_cancel_left₀ ha]

end OddFour
