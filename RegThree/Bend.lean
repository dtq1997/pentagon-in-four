module

public import RegThree.Owners

@[expose] public section

noncomputable section
/-! At a corner all the other endpoint contributions vanish. The identity is
used in the model coordinates; reflection only reverses the sign. -/
namespace RegThree
open Complex Set Filter
open scoped ComplexConjugate
variable {n : ℕ} {L : Layout n} {i : Fin 3} {p d z : ℂ} {P : Set ℂ}

theorem tip_mem (hc : IsClosed P) (ht : tip P p d ≠ 0) : p ∈ P := by
  by_contra h
  have no (u v) : ¬ Touch P p u v := fun w => h (w.ray hc).1
  exact ht (by simp only [tip,jump,bit_false (no _ _),sub_self,add_zero,neg_zero])

namespace Layout

theorem cancel (hd : d ≠ 0) (hi : tip (L.part i) z d ≠ 0) (ht : tip (frame n 1) z d = 0) :
    ∃ j, j ≠ i ∧ tip (L.part j) z d ≠ 0 := by
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨k,hk,_,hh⟩ := L.tiles hj.symm
  by_cases h : tip (L.part j) z d = 0
  · refine ⟨k,hk,fun h' => hi ?_⟩
    simpa only [h,h',ht,add_zero] using hh.add_tip z hd
  · exact ⟨j,hj,h⟩

theorem Contact.tip (hc : L.Contact i p) (hn : 5 ≤ n) (hs : L.Separate) (hd : d ≠ 0) :
    RegThree.tip L.P p d = RegThree.tip (frame n (L.base i)) (L.radius i p) d := by
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨k,hk,_,hh⟩ := L.tiles hj.symm
  have h0 (m) (hm : m ≠ i) : RegThree.tip ((L.f i).symm '' L.part m) p d = 0 := by
    by_contra ht
    obtain ⟨w,hw,he⟩ := tip_mem ((L.region m).image (L.f i).symm).closed ht
    have hw' : L.f i p ∈ L.part m := by rw [← he,IsometryEquiv.apply_symm_apply]; exact hw
    exact hm (owner hn hs hc.corner hw' ⟨_,hc.mem,rfl⟩)
  have he : (L.f i).symm '' L.part i = L.P := by simp [part,image_image]
  simpa only [h0 j hj,h0 k hk,he,add_zero,L.back_frame,tip_shift,radius] using
    (hh.image (L.f i).symm).add_tip p hd

theorem pull_touch (L : Layout n) (i) (z d e : ℂ) :
    Touch (L.part i) z d e ↔ Touch L.P ((L.f i).symm z) (L.pullDir i d) (L.pullDir i e) := by
  have h (x) : x ∈ L.part i ↔ (L.f i).symm x ∈ L.P := by
    constructor
    · rintro ⟨w,hw,rfl⟩; rwa [IsometryEquiv.symm_apply_apply]
    · exact fun hw => ⟨_,hw,IsometryEquiv.apply_symm_apply ..⟩
  simp only [Touch,probe,frequently_bind,frequently_map,h,L.pull_add]

theorem pull_tip (L : Layout n) (i) (z d : ℂ) : tip (L.part i) z d ≠ 0 ↔
    tip L.P ((L.f i).symm z) (L.pullDir i d) ≠ 0 := by
  rw [tip,tip,jump,jump,jump,jump]
  simp only [L.pull_touch,pullDir]
  cases (L.stance i).rev <;> simp only [Bool.false_eq_true,ite_false,ite_true,map_neg,map_mul,
    conj_I,mul_neg,neg_mul,neg_neg,mul_assoc]
  omega

end Layout
end RegThree

/-! Turn once at the exterior angle. Two such turns still point strictly
inside the supporting half-plane: this is where n > 4 matters. -/
namespace RegThree
open Complex Set
variable {n : ℕ} {b : Bool} {x y z p v : ℂ} {V : Set ℂ}

theorem adj_ne_zero (hn : 0 < n) (hv : v ≠ 0) (b : Bool) : adj n b v ≠ 0 := by
  have hr := (root_primitive hn).ne_zero hn.ne'
  cases b <;> simp [adj,hv,hr]

theorem adj_norm (n : ℕ) (b : Bool) (v : ℂ) : ‖adj n b v‖ = ‖v‖ := by
  cases b <;> simp [adj,root]

theorem adj_out (n : ℕ) (b : Bool) (x : ℂ) : adj n b (out n b x) = out n b (adj n b x) := by
  rw [out,out,adj,adj,adj,sub_mul]

theorem adj_reverse (hn : 0 < n) (b : Bool) (x : ℂ) : adj n b (out n (!b) x) = -out n b x := by
  have hr := (root_primitive hn).ne_zero hn.ne'
  cases b <;> simp [adj,out,sub_mul,hr]

private theorem turn_height (hv : v ≠ 0) (b : Bool) (a : ℂ) :
    height (orient b v) (v * (if b then a else star a)) = a.im := by
  change (v * _ / orient b v).im = _
  cases b <;> simp [orient,mul_div_cancel_left₀ _ hv,div_neg]

theorem root_up (hn : 5 ≤ n) : 0 < (root n).im := by
  obtain ⟨h1,h2⟩ := step_bounds hn
  rw [root,cis,exp_ofReal_mul_I_im]; exact Real.sin_pos_of_pos_of_lt_pi h1 (by linarith)

theorem bend_up (hn : 5 ≤ n) (hv : v ≠ 0) (b : Bool) :
    0 < height (orient b v) (adj n b v) ∧ 0 < height (orient b v) (adj n b (adj n b v)) := by
  have h (a : ℂ) : height (orient b v) (v * (if b then a else star a)) = a.im := turn_height hv b _
  have hu : 0 < (root n * root n).im := by
    obtain ⟨h1,h2⟩ := step_bounds hn
    rw [root,← cis_add,cis,exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : star (root n) = (root n)⁻¹ := conj_root n
  rw [← h] at hu
  have hh := root_up hn
  rw [← h] at hh
  cases b <;> simpa [adj,star_mul,hc,mul_assoc] using And.intro hh hu

/-- At a first support point neither incident ray can be parallel to the turned direction. -/
theorem no_bend (hn : 5 ≤ n) (hv : v ≠ 0) (hw : Wins b V p (orient b v))
    (hr : ∀ c, Ray V p (out n c z)) (c : Bool) :
    ¬(out n c z = adj n b v ∨ out n c z = -adj n b v) := by
  obtain ⟨h1,h2⟩ := bend_up hn hv b
  rintro (h|h)
  · by_cases he : c = b
    · subst c
      have he' := adj_reverse (by omega : 0 < n) b z
      rw [h,adj,adj,← neg_mul] at he'
      have hrev : out n (!b) z = -v := mul_right_cancel₀
        (show (if b then root n else (root n)⁻¹) ≠ 0 by simpa [adj] using adj_ne_zero (by omega : 0 < n) one_ne_zero b) he'
      exact hw.no_back hv (hrev ▸ hr (!b))
    · have ha : c = !b := by cases c <;> cases b <;> simp_all
      rw [ha] at h
      have he' := adj_reverse (by omega : 0 < n) b z
      rw [h] at he'
      exact hw.no_down h2 (by rw [he',neg_neg]; exact hr b)
  · exact hw.no_down h1 (h ▸ hr c)
end RegThree

/-! Nonzero endpoint mass on a frame is incident to an actual side. -/
namespace RegThree
open Complex Set
variable {n : ℕ} {y x z d : ℂ}

private theorem bottom_incident (hn : 5 ≤ n) (hy : ‖y‖ = 1) (hd : ‖d‖ = ‖root n - 1‖)
    (ht : bottom (frame n y) z d ≠ 0) :
    z ∈ crown n y ∧ ∃ b, out n b z = d ∨ out n b z = -d := by
  have hpos : 0 < n := by omega
  have hr := sub_ne_zero.mpr ((root_primitive hpos).ne_one (by omega))
  let a := d/(root n - 1)
  have ha : ‖a‖ = 1 := by unfold a; rw [norm_div,hd,div_self (norm_ne_zero_iff.mpr hr)]
  have he : dir n a = d := div_mul_cancel₀ _ hr
  rw [← he,frame_bottom hn hy ha] at ht
  split at ht
  next h =>
    change a ∈ crown n y at h
    by_cases h1 : z = a
    · subst z; exact ⟨h,true,.inl ((out_true ..).trans he)⟩
    have h2 : z = a*root n := by
      by_contra h2
      exact ht (by rw [bit_false h1,bit_false h2,sub_self])
    subst z
    exact ⟨next_mem h hpos,false,.inr (by rw [back_dir hpos,mul_inv_cancel_right₀ ((root_primitive hpos).ne_zero hpos.ne'),he])⟩
  next => exact (ht rfl).elim

theorem tip_incident (hn : 5 ≤ n) (hy : ‖y‖ = 1) (hb : Body (frame n y)) (hd : ‖d‖ = ‖root n - 1‖)
    (ht : tip (frame n y) z d ≠ 0) :
    z ∈ crown n y ∧ ∃ b, out n b z = d ∨ out n b z = -d := by
  have hne := sub_ne_zero.mpr ((root_primitive (by omega : 0 < n)).ne_one (by omega))
  rw [tip_body hb _ (norm_ne_zero_iff.mp (hd.trans_ne (norm_ne_zero_iff.mpr hne)))] at ht
  by_cases h : bottom (frame n y) z d = 0
  · rw [h,zero_add] at ht
    simpa only [neg_neg,or_comm] using bottom_incident hn hy ((norm_neg d).trans hd) ht
  exact bottom_incident hn hy hd h

theorem tip_start (hn : 5 ≤ n) (hy : ‖y‖ = 1) (hb : Body (frame n y)) (hx : x ∈ crown n y) :
    tip (frame n y) x (dir n x) ≠ 0 := by
  have hx' := crown_ne hx (by omega) (norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero))
  have hx1 := crown_unit (by omega) hy hx
  have h1 : x ≠ x*root n := (adj_ne hn hx' true).symm
  have h2 : x ≠ -x*root n := by
    intro h
    rw [neg_mul,← mul_neg] at h
    have hr : 1 = -root n := mul_left_cancel₀ hx' ((mul_one _).trans h)
    have e := congrArg im hr
    rw [one_im,neg_im] at e
    exact (root_up hn).ne (neg_eq_zero.mp e.symm).symm
  have h3 : x ≠ -x := fun h => hx' (self_eq_neg.mp h)
  rw [tip_body hb _ (dir_ne hn hx'),show -dir n x = dir n (-x) by rw [dir,dir,neg_mul],
    frame_bottom hn hy hx1,frame_bottom hn hy ((norm_neg _).trans hx1)]
  rw [ite_eq_left (show x^n = y^n from hx),bit_false h1,bit_true rfl,bit_false h2,bit_false h3]; simp
end RegThree
