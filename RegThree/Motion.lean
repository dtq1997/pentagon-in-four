module

public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.Analysis.Complex.Isometry
public import RegThree.Regular

@[expose] public section

noncomputable section
/-! Move whole regions, never their individual components. -/
namespace RegThree
open Set Complex Filter
open scoped ComplexConjugate
variable {P Q R T : Set ℂ}

abbrev Iso := ℂ ≃ᵢ ℂ

theorem iso_hull {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E ≃ᵢ F) (V : Set E) :
    g '' convexHull ℝ V = convexHull ℝ (g '' V) :=
  g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap.image_convexHull V

theorem iso_int {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    (g : E ≃ᵢ F) (V : Set E) : g '' interior V = interior (g '' V) :=
  g.toHomeomorph.image_interior V

theorem iso_form (g : Iso) : ∃ (x : Circle) (b : Bool), ∀ z : ℂ,
    g z = g 0 + x * (if b then conj z else z) := by
  obtain ⟨x,h|h⟩ := linear_isometry_complex g.toRealLinearIsometryEquiv
  · refine ⟨x,false,fun z => ?_⟩
    have he := g.toRealLinearIsometryEquiv_apply z
    rw [h,rotation_apply] at he
    simpa only [Bool.false_eq_true,ite_false,ite_true] using (show g z = g 0 + _ from ((congrArg (g 0 + ·) he).trans (add_sub_cancel ..)).symm)
  · refine ⟨x,true,fun z => ?_⟩
    have he := g.toRealLinearIsometryEquiv_apply z
    rw [h,LinearIsometryEquiv.trans_apply,rotation_apply,conjLIE_apply] at he
    simpa only [Bool.false_eq_true,ite_false,ite_true] using (show g z = g 0 + _ from ((congrArg (g 0 + ·) he).trans (add_sub_cancel ..)).symm)

theorem Region.image (h : Region P) (g : Iso) : Region (g '' P) := by
  obtain ⟨K,hf,hk,rfl⟩ := h
  refine ⟨_,hf.image (Set.image g),?_,image_sUnion⟩
  rintro _ ⟨C,hc,rfl⟩
  obtain ⟨⟨V,hV,rfl⟩,hi⟩ := hk C hc
  exact ⟨⟨_,hV.image g,iso_hull g V⟩,by rw [← iso_int]; exact hi.image _⟩

theorem Tiles.image (h : Tiles T P Q R) (g : Iso) : Tiles (g '' T) (g '' P) (g '' Q) (g '' R) := by
  refine ⟨h.first.image g,h.second.image g,h.third.image g,by rw [← h.cover,image_union,image_union],?_,?_,?_⟩
  all_goals rw [← iso_int,← iso_int,disjoint_image_iff g.injective]
  · exact h.ab
  · exact h.ac
  · exact h.bc

def shift (t : ℂ) (P : Set ℂ) := (fun z => t + z) '' P

def turn (y : Circle) (P : Set ℂ) := (fun z => (y:ℂ)*z) '' P

def flip (P : Set ℂ) := conj '' P

def reflect (b : Bool) (P : Set ℂ) := if b then flip P else P

theorem Region.turned (h : Region P) (y : Circle) : Region (turn y P) := h.image (rotation y).toIsometryEquiv

theorem Region.flipped (h : Region P) : Region (flip P) := h.image conjLIE.toIsometryEquiv

theorem Tiles.turned (h : Tiles T P Q R) (y : Circle) :
    Tiles (turn y T) (turn y P) (turn y Q) (turn y R) := h.image (rotation y).toIsometryEquiv

theorem Tiles.flipped (h : Tiles T P Q R) : Tiles (flip T) (flip P) (flip Q) (flip R) :=
  h.image conjLIE.toIsometryEquiv

theorem Tiles.shifted (h : Tiles T P Q R) (t : ℂ) :
    Tiles (shift t T) (shift t P) (shift t Q) (shift t R) := h.image (IsometryEquiv.addLeft t)

@[simp] theorem turn_turn (x y : Circle) (P : Set ℂ) : turn x (turn y P) = turn (x*y) P := by
  simp only [turn,image_image,Circle.coe_mul,mul_assoc]

@[simp] theorem turn_one (P : Set ℂ) : turn 1 P = P := by simp [turn]

@[simp] theorem shift_shift (s t : ℂ) (P : Set ℂ) : shift s (shift t P) = shift (s+t) P := by
  simp only [shift,image_image,add_assoc]

@[simp] theorem shift_zero (P : Set ℂ) : shift 0 P = P := by simp [shift]

theorem turn_shift (x : Circle) (t : ℂ) (P : Set ℂ) : turn x (shift t P) = shift (x*t) (turn x P) := by
  simp only [turn,shift,image_image,mul_add]

@[simp] theorem flip_flip (P : Set ℂ) : flip (flip P) = P := by simp [flip,image_image]

theorem flip_shift (t : ℂ) (P : Set ℂ) : flip (shift t P) = shift (conj t) (flip P) := by
  simp only [flip,shift,image_image,map_add]

theorem flip_turn (x : Circle) (P : Set ℂ) : flip (turn x P) = turn x⁻¹ (flip P) := by
  simp only [flip,turn,image_image,map_mul,Circle.coe_inv,inv_eq_conj (Circle.norm_coe x)]

theorem turn_frame (n : ℕ) (x : Circle) : turn x (frame n 1) = frame n x := by
  change (rotation x).toIsometryEquiv '' convexHull ℝ _ = convexHull ℝ _
  rw [iso_hull]; congr 1
  change (fun z => (x:ℂ)*z) '' crown n 1 = crown n x
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    change z^n = 1^n at hz
    change ((x:ℂ)*z)^n = _
    rw [mul_pow,hz,one_pow,mul_one]
  · intro h
    refine ⟨w/x,?_,mul_div_cancel₀ _ (Circle.coe_ne_zero x)⟩
    change (w/(x:ℂ))^n = 1^n
    rw [div_pow,show w^n = (x:ℂ)^n from h,div_self (pow_ne_zero _ (Circle.coe_ne_zero x)),one_pow]

@[simp] theorem flip_frame (n : ℕ) : flip (frame n 1) = frame n 1 := by
  change conjLIE.toIsometryEquiv '' convexHull ℝ _ = convexHull ℝ _
  rw [iso_hull]; congr 1
  change conj '' crown n 1 = crown n 1
  have f {z} (h : z ∈ crown n 1) : conj z ∈ crown n 1 := by
    change (conj z)^n = 1^n; rw [← map_pow,show z^n = 1^n from h,one_pow,map_one]
  exact Subset.antisymm (image_subset_iff.mpr fun _ => f) fun z hz => ⟨_,f hz,conj_conj z⟩

variable {n : ℕ}

theorem frame_body (hn : 0 < n) (ht : (interior (frame n 1)).Nonempty) (x : Circle) :
    Body (frame n x) := by
  have h : turn x (frame n 1) = frame n x := turn_frame n x
  have he : (rotation x).toIsometryEquiv '' frame n 1 = frame n x := h
  refine ⟨convex_convexHull ..,?_,?_⟩
  · rw [← he]
    exact (rotation x).toIsometryEquiv.toHomeomorph.isClosedMap _ ((crown_finite hn).isClosed_convexHull _)
  · rw [← he,← iso_int]; exact ht.image _

theorem touch_shift (P : Set ℂ) (t z d e : ℂ) : Touch (shift t P) z d e ↔ Touch P (z-t) d e := by
  simp only [Touch,probe,frequently_bind,frequently_map,shift,mem_image]
  have h (a b : ℝ) : (∃ w ∈ P, t+w = z + a • d + b • e) ↔ z-t + a • d + b • e ∈ P := by
    rw [show z + a • d + b • e = t + (z-t + a • d + b • e) by abel]
    simp
  simp_rw [h]

theorem tip_shift (P : Set ℂ) (t z d : ℂ) : tip (shift t P) z d = tip P (z-t) d := by
  simp only [tip,jump,touch_shift]

end RegThree
