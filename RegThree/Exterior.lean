module

public import RegThree.Support
public import RegThree.Motion

@[expose] public section

noncomputable section
/-! Evaluate the endpoint equation for a translated outer frame. -/
namespace RegThree
open Set Complex Filter AddMonoidAlgebra
variable {P Q R : Set ℂ} {n : ℕ} {o s t y d : ℂ}

def rayDir (n j : ℕ) := dir n (root n ^ j)

theorem rayDir_ne (hn : 5 ≤ n) (j : ℕ) : rayDir n j ≠ 0 :=
  dir_ne hn (pow_ne_zero _ ((root_primitive (by omega : 0 < n)).ne_zero (by omega)))

private theorem mass_bit (x z : ℂ) : (X x).coeff z = bit (z = x) := by
  by_cases h : z = x <;> simp [X,h,bit]

private theorem coeff_hit (x y z u v : ℂ) (n : ℕ) :
    ((X u - X v)*hit n y x).coeff z = if y^n = 1 then bit (z-x = u) - bit (z-x = v) else 0 := by
  rw [mul_comm,hit]
  split
  · rw [shift_coeff,coeff_sub,sub_apply,mass_bit,mass_bit]
  · simp

theorem tip_frame (hn : 5 ≤ n) (hy : ‖y‖ = 1) (hb : Body (frame n y)) (j : ℕ) (z : ℂ) :
    tip (shift (y*o) (frame n y)) z (rayDir n j) = (row n (root n) o j y).coeff z := by
  have ha : ‖root n^j‖ = 1 := by rw [root_pow,cis_norm]
  have e : -dir n (root n^j) = dir n (-(root n^j)) := by rw [dir,dir,neg_mul]
  have ht : ((-(root n^j))^n = y^n) ↔ ((-y)^n = 1) := by
    rw [neg_pow,root_pow_n (by omega),mul_one,neg_pow y]
    constructor
    · intro h; rw [← h,← mul_pow]; norm_num
    · intro h
      have hs : (-1:ℂ)^n * (-1:ℂ)^n = 1 := by rw [← mul_pow]; norm_num
      exact (mul_right_injective₀ (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero))) (hs.trans h.symm)
  rw [tip_shift,tip_body hb _ (rayDir_ne hn j),rayDir,e,frame_bottom hn hy ha,
    frame_bottom hn hy (by rwa [norm_neg]),neg_mul,← pow_succ,
    row,edge,opp,coeff_add,add_apply,coeff_hit,coeff_hit]
  simp only [ht,root_pow_n (by omega : 0 < n),show (1:ℂ) = y^n ↔ y^n = 1 from eq_comm]

theorem Tiles.equation (hn : 5 ≤ n) (hy : ‖y‖ = 1) (hb : Body (frame n y))
    (hp : Region P) (hq : Region Q) (hr : Region R)
    (h : Tiles (shift (y*o) (frame n y)) P (shift s Q) (shift t R)) (j : ℕ) :
    tips P (rayDir n j) + X s * tips Q (rayDir n j) + X t * tips R (rayDir n j) =
      row n (root n) o j y := by
  have hd := rayDir_ne hn j
  apply AddMonoidAlgebra.ext
  ext z
  rw [coeff_add,add_apply,coeff_add,add_apply,shift_coeff,shift_coeff,hp.coeff hd,hq.coeff hd,hr.coeff hd,
      ← tip_shift Q s z,← tip_shift R t z, h.add_tip z hd,tip_frame hn hy hb]
end RegThree

/-! Moving the frame changes the direction by the inverse rotation. -/
namespace RegThree
open Set Complex Filter Function AddMonoidAlgebra
variable {P : Set ℂ} {d : ℂ}

theorem touch_turn (P : Set ℂ) (y : Circle) (z d e : ℂ) :
    Touch (turn y P) z d e ↔ Touch P (z/y) (d/y) (e/y) := by
  have hy := Circle.coe_ne_zero y
  have h (w : ℂ) : w ∈ turn y P ↔ w/(y:ℂ) ∈ P := by
    constructor
    · rintro ⟨v,hv,rfl⟩; rwa [mul_div_cancel_left₀ _ hy]
    · exact fun hw => ⟨_,hw,mul_div_cancel₀ _ hy⟩
  simp only [Touch,probe,frequently_bind,frequently_map,h,add_div,real_smul,mul_div_assoc]

theorem tip_turn (P : Set ℂ) (y : Circle) (z d : ℂ) :
    tip (turn y P) z d = tip P (z/y) (d/y) := by
  have h (w : ℂ) : w*I/y = w/y*I := mul_div_right_comm ..
  simp only [tip,jump,touch_turn,neg_div,h]

private theorem finite_direction_fiber (hd : d ≠ 0) (a : ℂ) :
    {y : Circle | axis (d/y) = a}.Finite := by
  by_cases h : ∃ y : Circle, axis (d/y) = a
  · obtain ⟨x,hx⟩ := h
    refine (Set.finite_singleton x |>.insert (-x)).subset ?_
    intro y hy
    have h' : axis (d/(y:ℂ)) = axis (d/x) := Eq.trans hy hx.symm
    rw [axis_div,axis_div,axis_unit (Circle.norm_coe y),axis_unit (Circle.norm_coe x)] at h'
    rw [div_eq_mul_inv,div_eq_mul_inv] at h'
    have he := inv_injective (mul_left_cancel₀ (axis_ne hd) h')
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he
    · exact .inr (Circle.ext he)
    · exact .inl (Circle.ext (by rw [Circle.coe_neg]; exact he))
  · exact (Set.finite_empty).subset fun x hx => (h ⟨x,hx⟩).elim

theorem Region.finite_angles (hp : Region P) (hd : d ≠ 0) :
    HasFiniteSupport (fun y => tips (turn y P) d) := by
  apply (hp.axes.biUnion (fun a _ => finite_direction_fiber hd a)).subset
  intro y hy
  obtain ⟨z,hz⟩ := Finsupp.ne_iff.mp (mt coeff_eq_zero.mp (show tips (turn y P) d ≠ 0 from hy))
  rw [(hp.turned y).coeff hd,tip_turn,zero_apply] at hz
  exact mem_iUnion₂.mpr ⟨_,⟨_,_,div_ne_zero hd (Circle.coe_ne_zero y),hz,rfl⟩,rfl⟩
end RegThree
