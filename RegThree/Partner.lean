module

public import RegThree.Exterior
public import RegThree.Inverse

@[expose] public section

noncomputable section
/-! Both orientation classes. The signs act on frames, not on coefficients. -/
namespace RegThree
open Set Complex Function
open scoped ComplexConjugate

abbrev View := Bool × Circle

def view (v : View) (P : Set ℂ) := turn v.2 (reflect v.1 P)

def vect (v : View) (t : ℂ) := (v.2:ℂ) * (if v.1 then conj t else t)

def follow (b : Bool) (x : Circle) : Equiv.Perm View := Equiv.prodShear
  (if b then Equiv.swap false true else Equiv.refl _)
  (fun c => Equiv.mulRight (if c then x⁻¹ else x))

theorem follow_dihedral (x y : Circle) (b : Bool) : Dihedral (follow false x) (follow b y) := by
  cases b
  · left; rintro ⟨_|_,u⟩
    · change (false,u*y*x) = (false,u*x*y); rw [mul_right_comm]
    · change (true,u*y⁻¹*x⁻¹) = (true,u*x⁻¹*y⁻¹); rw [mul_right_comm]
  · right; rintro ⟨_|_,u⟩
    · change (true,u*x*y*x⁻¹) = (true,u*y); rw [mul_right_comm u x y,mul_inv_cancel_right]
    · change (false,u*x⁻¹*y⁻¹*x) = (false,u*y⁻¹); rw [mul_right_comm u x⁻¹ y⁻¹,inv_mul_cancel_right]

theorem follow_period (x : Circle) (n : ℕ) (h : x^n = 1) (v : View) : (follow false x)^[n] v = v := by
  obtain ⟨b,u⟩ := v
  have he (k : ℕ) : (follow false x)^[k] (b,u) = (b,u * (if b then x⁻¹ else x)^k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [iterate_succ_apply',ih,pow_succ,← mul_assoc]; rfl
  rw [he]; cases b <;> simp [h]

variable {P Q R T : Set ℂ} {n : ℕ}

theorem view_step (v : View) (b : Bool) (x : Circle) (t : ℂ) (P : Set ℂ) :
    view v (shift t (turn x (reflect b P))) = shift (vect v t) (view (follow b x v) P) := by
  obtain ⟨c,y⟩ := v
  cases c <;> cases b <;> simp [view,reflect,follow,vect,Equiv.prodShear,turn_shift,flip_shift,flip_turn]

theorem Region.viewed (hp : Region P) (v : View) : Region (view v P) := by
  obtain ⟨_|_,y⟩ := v
  · exact hp.turned y
  · exact hp.flipped.turned y

theorem Tiles.viewed (h : Tiles (frame n 1) P Q R) (v : View) :
    Tiles (frame n v.2) (view v P) (view v Q) (view v R) := by
  obtain ⟨_|_,y⟩ := v
  · have e := h.turned y; rw [turn_frame] at e; exact e
  · have e := h.flipped.turned y; rw [flip_frame,turn_frame] at e; exact e

theorem Region.finite_views (hp : Region P) {d : ℂ} (hd : d ≠ 0) :
    HasFiniteSupport (fun v => tips (view v P) d) := by
  apply (finite_univ.prod ((hp.finite_angles hd).union (hp.flipped.finite_angles hd))).subset
  rintro ⟨_|_,y⟩ hy
  · exact ⟨mem_univ _,.inl hy⟩
  · exact ⟨mem_univ _,.inr hy⟩

private theorem double_weight {f : Circle → ℤ} (hf : HasFiniteSupport f) :
    (∑ᶠ v : View, f v.2) = 2 * ∑ᶠ y, f y := by
  classical
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ ×ˢ hf.toFinset) _ (by
    intro v hv; exact Finset.mem_product.mpr ⟨Finset.mem_univ _,hf.mem_toFinset.mpr hv⟩),
    finsum_eq_sum_of_support_subset (s := hf.toFinset) f (fun _ h => hf.mem_toFinset.mpr h),
    Finset.sum_product,Fintype.sum_bool,two_mul]

private theorem count_views (hn : 0 < n) (h3 : ¬3 ∣ n) :
    ¬3 ∣ ∑ᶠ v : View, weight (hit n v.2 0 + hit n (-v.2) 0) := by
  have hr := root_primitive hn
  have hf := (hit_count hn hr (fun _ => 0)).1
  have hh : HasFiniteSupport (fun y : Circle => weight (hit n (-y) 0)) :=
    HasFiniteSupport.comp_of_injective (f := fun y : Circle => weight (hit n y 0)) (g := Neg.neg) neg_injective hf
  have ht : HasFiniteSupport (fun y : Circle => weight (hit n y 0 + hit n (-y) 0)) := by
    simp only [map_add]; exact hf.fun_add hh
  rw [double_weight ht,hit_total hn hr (fun _ => 0)]; omega

/-- No two pieces can be related by a direct motion whose rotation has period n. -/
theorem no_aligned (hn : 5 ≤ n) (h3 : ¬3 ∣ n) (ht : (interior (frame n 1)).Nonempty)
    {x y : Circle} {s t : ℂ} {b : Bool} (hx : x^n = 1)
    (h : Tiles (frame n 1) P (shift s (turn x P)) (shift t (turn y (reflect b P)))) : False := by
  obtain ⟨W,hw⟩ := endpoint_kernel (a := follow false x) (b := follow b y)
    (s := fun v => vect v s) (t := fun v => vect v t)
    (F := fun j v => tips (view v P) (rayDir n j)) (A := fun v => hit n v.2 0)
    (B := fun v => hit n (-v.2) 0) hn h3 (root_primitive (by omega)) (count_views (by omega) h3)
    (fun j => h.first.finite_views (rayDir_ne hn j)) (by
      intro j v
      have he := h.viewed v
      rw [show view v (shift s (turn x P)) = _ from view_step v false x s P,view_step] at he
      rw [show frame n ↑v.2 = shift (v.2*(0:ℂ)) (frame n v.2) by rw [mul_zero,shift_zero]] at he
      simpa only [row,mul_zero] using he.equation (o := 0) hn (Circle.norm_coe _) (frame_body (by omega) ht _)
        (h.first.viewed v) (h.first.viewed _) (h.first.viewed _) j)
  exact hw.not_period h3 (follow_dihedral ..) (follow_period x n hx)
end RegThree

/-! From three actual translated regions to the endpoint obstruction. -/
namespace RegThree
open Set Complex
variable {P : Set ℂ} {n : ℕ} {ρ : Circle} {o s t : ℂ}

theorem inverse_tiles (hn : 5 ≤ n) (h3 : ¬3 ∣ n) (ht : (interior (frame n 1)).Nonempty)
    (h : Tiles (shift o (frame n 1)) P (turn ρ⁻¹ P) (shift t (turn ρ P))) : False := by
  apply inverse_obstruction (F := fun j y => tips (turn y P) (rayDir n j))
    (t := t) (o := o) (ρ := ρ) hn h3 (root_primitive (by omega))
  · exact fun j => h.first.finite_angles (rayDir_ne hn j)
  intro j y
  have he := h.turned y
  rw [turn_shift,turn_frame,turn_turn,turn_shift,turn_turn] at he
  have he' : Tiles (shift (y*o) (frame n y)) (turn y P) (shift 0 (turn (y*ρ⁻¹) P))
      (shift (y*t) (turn (y*ρ) P)) := by rw [shift_zero]; exact he
  simpa only [X_zero,one_mul] using he'.equation (o := o) hn (Circle.norm_coe y)
    (frame_body (by omega) ht y) (h.first.turned y) (h.first.turned _) (h.first.turned _) j

theorem turn_pair (hn : 5 ≤ n) (h3 : ¬3 ∣ n) (ht : (interior (frame n 1)).Nonempty)
    (hr : ρ ≠ 1) (h : Tiles (frame n 1) P (shift s (turn ρ P)) (shift t (turn ρ⁻¹ P))) : False := by
  let u := s / ((ρ:ℂ)-1)
  have hu : ↑ρ - (1:ℂ) ≠ 0 := sub_ne_zero.mpr (fun he => hr (Circle.ext he))
  have he : u+s = ρ*u := by
    have hs : u * ((ρ:ℂ)-1) = s := div_mul_cancel₀ _ hu
    linear_combination -hs
  have e := h.shifted u
  rw [shift_shift,shift_shift,he] at e
  apply inverse_tiles (ρ := ρ⁻¹) (o := u) (P := shift u P) (t := u+t-↑ρ⁻¹*u) hn h3 ht
  rw [inv_inv,turn_shift,turn_shift,shift_shift,sub_add_cancel]
  exact e
end RegThree

/-! A partner under any symmetry of the outer polygon suffices. -/
namespace RegThree
open Set Complex
open scoped ComplexConjugate
variable {T P Q R S : Set ℂ} {n : ℕ}

theorem Region.regular (hp : Region P) : closure (interior P) = P := by
  refine Subset.antisymm (closure_minimal interior_subset hp.closed) ?_
  obtain ⟨K,hf,hk,rfl⟩ := hp
  rintro z ⟨C,hc,hz⟩
  have hb := (hk C hc).body
  apply closure_mono (interior_mono (subset_sUnion_of_mem hc))
  rw [hb.convex.closure_interior_eq_closure_of_nonempty_interior hb.thick,hb.closed.closure_eq]
  exact hz

theorem Region.avoid (hp : Region P) (h : Disjoint (interior P) (interior Q)) :
    Disjoint P (interior Q) := by
  rw [← hp.regular]
  exact disjoint_left.mpr fun _ h' hq => by
    obtain ⟨x,hx,hy⟩ := ((isOpen_interior.eventually_mem hq).and_frequently
      (mem_closure_iff_frequently.mp h')).exists
    exact disjoint_left.mp h hy hx

theorem Tiles.swap (h : Tiles T P Q R) : Tiles T Q P R :=
  ⟨h.second,h.first,h.third,by rw [union_comm Q P,h.cover],h.ab.symm,h.bc,h.ac⟩

theorem Tiles.cycle (h : Tiles T P Q R) : Tiles T R P Q :=
  ⟨h.third,h.first,h.second,by rw [union_assoc,union_comm,h.cover],h.ac.symm,h.bc.symm,h.ab⟩

private theorem third_sub (h : Tiles T P Q R) (g : Tiles T P Q S) : R ⊆ S := by
  rw [← h.third.regular]
  apply closure_minimal _ g.third.closed
  intro z hz
  have ht : z ∈ P ∪ Q ∪ S := by rw [g.cover,← h.cover]; exact .inr (interior_subset hz)
  rcases ht with (hp|hq)|hs
  · exact (disjoint_left.mp (h.first.avoid h.ac) hp hz).elim
  · exact (disjoint_left.mp (h.second.avoid h.bc) hq hz).elim
  · exact hs

theorem Tiles.unique (h : Tiles T P Q R) (g : Tiles T P Q S) : R = S :=
  Subset.antisymm (third_sub h g) (third_sub g h)

theorem iso_region (g : Iso) (P : Set ℂ) :
    ∃ (t : ℂ) (x : Circle) (b : Bool), g '' P = shift t (turn x (reflect b P)) := by
  obtain ⟨x,b,h⟩ := iso_form g
  refine ⟨g 0,x,b,?_⟩
  cases b <;> simp only [shift,turn,reflect,flip,image_image,Bool.false_eq_true,ite_true,ite_false] <;> exact congrArg (fun f => f '' P) (funext h)

theorem turn_symmetry {x : Circle} (h : x^n = 1) : turn x (frame n 1) = frame n 1 := by
  rw [turn_frame,frame,frame,crown,crown,← Circle.coe_pow,h,Circle.coe_one,one_pow]

private theorem unflip {x : Circle} (h : R = turn x (flip R)) (g : Iso) :
    ∃ (t : ℂ) (u : Circle), g '' R = shift t (turn u R) := by
  obtain ⟨t,y,_|_,he⟩ := iso_region g R
  · exact ⟨t,y,he⟩
  · refine ⟨t,y*x⁻¹,?_⟩
    change g '' R = shift t (turn y (flip R)) at he
    rw [he,← turn_turn,show turn x⁻¹ R = flip R by conv_lhs => rw [h,turn_turn,inv_mul_cancel,turn_one]]

theorem no_partner (hn : 5 ≤ n) (h3 : ¬3 ∣ n) (ht : (interior (frame n 1)).Nonempty)
    {x : Circle} {b : Bool} (hx : x^n = 1) (h : Tiles (frame n 1) P (turn x (reflect b P)) R)
    (g : Iso) (hg : g '' R = P) : False := by
  cases b
  · obtain ⟨t,y,c,he⟩ := iso_region g.symm P
    have hgp : g.symm '' P = R := by rw [← hg,image_image]; simp
    rw [hgp] at he
    rw [he] at h
    exact no_aligned hn h3 ht (s := 0) hx (b := c) (t := t) (y := y) (by rw [shift_zero]; exact h)
  change Tiles (frame n 1) P (turn x (flip P)) R at h
  have hh := h.flipped.turned x
  rw [flip_frame,turn_symmetry hx,flip_turn,flip_flip,turn_turn,mul_inv_cancel,turn_one] at hh
  have hr := h.unique hh.swap
  obtain ⟨s,y,he⟩ := unflip hr g
  rw [hg] at he
  have h' := h.cycle
  rw [he,flip_shift,flip_turn,turn_shift,turn_turn,mul_comm x y⁻¹,← turn_turn,← hr] at h'
  by_cases hy : y = 1
  · exact no_aligned hn h3 ht (x := y) (y := y⁻¹) (b := false) (s := s) (t := x*conj s)
      (by rw [hy,one_pow]) h'
  exact turn_pair hn h3 ht hy h'
end RegThree
