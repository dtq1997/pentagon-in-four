module

public import OddFour.Criterion

@[expose] public section

/-! The separate case n = 3. All four copies are obtained by the three
translations and a half-turn in the midpoint dissection. -/
noncomputable section
open Set Pentagon
namespace OddFour
namespace Triangle

def region (a b c : Plane) := convexHull ℝ ({a,b,c} : Set Plane)
def half (x : Plane) := (1/2 : ℝ) • x

theorem region_polygonal {a b c : Plane} (h : 0 < planeSide a b c) :
    Polygonal (region a b c) := by
  have hs : {x : Plane | x ∈ [a,b,c]} = {a,b,c} := by ext; simp
  refine ⟨[[a,b,c]], by simp, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst p
    refine ⟨by simp, isClosed_closedPolygon _, ?_⟩
    rw [hs]
    exact nonempty_interior_of_triangle (by simp) (by simp) (by simp) h
  · simp only [List.mem_singleton, iUnion_iUnion_eq_left, hs, region]

private theorem first_side {a b c x : Plane} (h : 0 < planeSide a b c)
    (hx : x ∈ region a b c) : 0 ≤ planeSide b c x := by
  refine planeSide_nonneg_on_convexHull b c ?_ x hx
  intro y hy
  simp only [mem_insert_iff, mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl
  · rw [← planeSide_cycle]
    exact h.le
  · rw [planeSide_self_left]
  · rw [planeSide_self_right]

theorem region_iff {a b c : Plane} (h : 0 < planeSide a b c) (x : Plane) :
    x ∈ region a b c ↔
    0 ≤ planeSide b c x ∧ 0 ≤ planeSide c a x ∧ 0 ≤ planeSide a b x := by
  have hb : 0 < planeSide b c a := (planeSide_cycle a b c) ▸ h
  have hc : 0 < planeSide c a b := (planeSide_cycle b c a) ▸ hb
  constructor
  · intro hx
    refine ⟨first_side h hx, first_side hb ?_, first_side hc ?_⟩
    · have he : ({b,c,a} : Set Plane) = {a,b,c} := by ext; simp; tauto
      rwa [region, he]
    · have he : ({c,a,b} : Set Plane) = {a,b,c} := by ext; simp; tauto
      rwa [region, he]
  · rintro ⟨h0,h1,h2⟩
    exact mem_convexHull_of_triangle_sides (by simp) (by simp) (by simp) h h0 h1 h2

theorem side_half (a b c : Plane) :
    planeSide (half a) (half b) (half c) = planeSide a b c / 4 := by
  simp only [planeSide,planeDet,half,plane_sub_apply,plane_smul_apply]
  ring

private theorem half_add_self (v : Plane) : half v + half v = v := by
  rw [half,← add_smul, show (1/2 : ℝ) + 1/2 = 1 by norm_num, one_smul]

open scoped Pointwise in
theorem small_iff (a b c x : Plane) :
    x ∈ region (half a) (half b) (half c) ↔ x + x ∈ region a b c := by
  have he : region (half a) (half b) (half c) = half '' region a b c := by
    change _ = (1/2 : ℝ) • convexHull ℝ ({a,b,c} : Set Plane)
    rw [← convexHull_smul,Set.smul_set_insert,Set.smul_set_insert,Set.smul_set_singleton]
    rfl
  rw [he, Set.mem_image]
  exact ⟨fun ⟨y,hy,hx⟩ => by rw [← hx,half_add_self]; exact hy,
    fun hx => ⟨_,hx,by rw [half,smul_add]; exact half_add_self x⟩⟩

def corner (v : Plane) : Plane ≃ᵢ Plane := IsometryEquiv.constVAdd (half v)
def middle (a b c : Plane) : Plane ≃ᵢ Plane :=
  (IsometryEquiv.neg Plane).trans (corner (a+b+c))

def maps (a b c : Plane) : Fin 4 → (Plane ≃ᵢ Plane) :=
  ![corner a, corner b, corner c, middle a b c]

theorem corner_iff (a b c : Plane) (x v : Plane) :
    x ∈ corner v '' region (half a) (half b) (half c) ↔
    x+x-v ∈ region a b c := by
  obtain ⟨y,rfl⟩ := (corner v).surjective x
  simp only [Set.mem_image, (corner v).injective.eq_iff, exists_eq_right, small_iff]
  change _ ↔ half v + y + (half v + y) - v ∈ region a b c
  rw [add_add_add_comm,half_add_self,add_sub_cancel_left]

theorem middle_iff (a b c : Plane) (x : Plane) :
    x ∈ middle a b c '' region (half a) (half b) (half c) ↔
    a+b+c-(x+x) ∈ region a b c := by
  obtain ⟨y,rfl⟩ := (middle a b c).surjective x
  simp only [Set.mem_image, (middle a b c).injective.eq_iff, exists_eq_right, small_iff]
  let v := a+b+c
  change _ ↔ v - (half v + -y + (half v + -y)) ∈ region a b c
  rw [add_add_add_comm (half v),half_add_self,← neg_add,← sub_eq_add_neg,sub_sub_cancel]

private theorem side_corner (u v x w : Plane) :
    planeSide u v (x+x-w) = 2*planeSide u v x - planeSide u v w := by
  simp only [planeSide_eq, map_sub, map_add]
  ring

private theorem side_center (u v a b c x : Plane) :
    planeSide u v (a+b+c-(x+x)) =
    planeSide u v a + planeSide u v b + planeSide u v c - 2 * planeSide u v x := by
  simp only [planeSide_eq, map_sub, map_add]
  ring

def generic (a b c : Plane) : Set Plane :=
  {x | 2 * planeSide b c x ≠ planeSide a b c ∧
       2 * planeSide c a x ≠ planeSide a b c ∧
       2 * planeSide a b x ≠ planeSide a b c}

theorem dense_generic {a b c : Plane} (h : 0 < planeSide a b c) : Dense (generic a b c) := by
  let good (u v : Plane) := {x | 2 * planeSide u v x ≠ planeSide a b c}
  have ho (u v) : IsOpen (good u v) :=
    isOpen_ne_fun (continuous_const.mul (continuous_planeSide u v)) continuous_const
  have hd (u v) : Dense (good u v) := by
    apply dense_iff_inter_open.mpr
    intro U hu hn
    by_contra hnone
    have he : ∀ x ∈ U, planeSide u v x = planeSide a b c / 2 := by
      intro x hx
      have hx' : 2 * planeSide u v x = planeSide a b c := not_not.mp fun e => hnone ⟨x,hx,e⟩
      exact (eq_div_iff two_ne_zero).mpr ((mul_comm ..).trans hx')
    exact (half_pos h).ne ((side_constant hu hn he u).symm.trans (planeSide_self_left ..)).symm
  exact (hd b c).inter_of_isOpen_left ((hd c a).inter_of_isOpen_left (hd a b) (ho c a)) (ho b c)

private theorem weights (p : Fin 4 → Prop) (x y z d : ℝ) (h : 0 < d) (hs : x+y+z=d)
    (ha : p 0 ↔ 0 ≤ 2*x-d ∧ 0 ≤ 2*y ∧ 0 ≤ 2*z)
    (hb : p 1 ↔ 0 ≤ 2*x ∧ 0 ≤ 2*y-d ∧ 0 ≤ 2*z)
    (hc : p 2 ↔ 0 ≤ 2*x ∧ 0 ≤ 2*y ∧ 0 ≤ 2*z-d)
    (hm : p 3 ↔ 0 ≤ d-2*x ∧ 0 ≤ d-2*y ∧ 0 ≤ d-2*z)
    (hx : 2*x ≠ d) (hy : 2*y ≠ d) (hz : 2*z ≠ d) :
    ((0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z) ↔ ∃ i, p i) ∧ ∀ i j, p i → p j → i=j := by
  -- A corner owns the point if its weight exceeds half. Otherwise the centre does.
  let owner : Fin 4 := if d ≤ 2*x then 0 else if d ≤ 2*y then 1 else if d ≤ 2*z then 2 else 3
  have cover : 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z → p owner := by
    rintro ⟨u,v,w⟩
    have a := mul_nonneg zero_le_two u
    have b := mul_nonneg zero_le_two v
    have c := mul_nonneg zero_le_two w
    unfold owner
    split_ifs with h₁ h₂ h₃
    · exact ha.mpr ⟨sub_nonneg.mpr h₁,b,c⟩
    · exact hb.mpr ⟨a,sub_nonneg.mpr h₂,c⟩
    · exact hc.mpr ⟨a,b,sub_nonneg.mpr h₃⟩
    · exact hm.mpr ⟨sub_nonneg.mpr (le_of_not_ge h₁),sub_nonneg.mpr (le_of_not_ge h₂),
        sub_nonneg.mpr (le_of_not_ge h₃)⟩
  have locate (i : Fin 4) (hi : p i) : (0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z) ∧ i = owner := by
    have cases4 : ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide
    rcases cases4 i with rfl|rfl|rfl|rfl <;> unfold owner <;> grind
  exact ⟨⟨fun h => ⟨owner,cover h⟩,fun ⟨i,hi⟩ => (locate i hi).1⟩,
    fun i j hi hj => (locate i hi).2.trans (locate j hj).2.symm⟩

theorem dissect {a b c : Plane} (h : 0 < planeSide a b c) :
    Dissects (region a b c) (region (half a) (half b) (half c)) (maps a b c) := by
  let p := region (half a) (half b) (half c)
  have gen (x : Plane) (hx : x ∈ generic a b c) :
      (x ∈ region a b c ↔ ∃ i, x ∈ maps a b c i '' p) ∧
      ∀ i j, x ∈ maps a b c i '' p → x ∈ maps a b c j '' p → i=j := by
    have hb := (planeSide_cycle a b c).symm
    have hc := (planeSide_cycle b c a).symm.trans hb
    rw [region_iff h]
    refine weights (fun i => x ∈ maps a b c i '' p) _ _ _ _ h (cramer_weights_sum a b c x)
      ?_ ?_ ?_ ?_ hx.1 hx.2.1 hx.2.2
    · change x ∈ corner a '' p ↔ _
      rw [show x ∈ corner a '' p ↔ _ from corner_iff a b c x a, region_iff h]
      simp only [side_corner, planeSide_self_left, planeSide_self_right, hb, sub_zero]
    · change x ∈ corner b '' p ↔ _
      rw [show x ∈ corner b '' p ↔ _ from corner_iff a b c x b, region_iff h]
      simp only [side_corner, planeSide_self_left, planeSide_self_right, hc, sub_zero]
    · change x ∈ corner c '' p ↔ _
      rw [show x ∈ corner c '' p ↔ _ from corner_iff a b c x c, region_iff h]
      simp only [side_corner, planeSide_self_left, planeSide_self_right, sub_zero]
    · change x ∈ middle a b c '' p ↔ _
      rw [show x ∈ middle a b c '' p ↔ _ from middle_iff a b c x, region_iff h]
      simp only [side_center, planeSide_self_left, planeSide_self_right, hb, hc, add_zero, zero_add]
  exact dissects_of_dense (region_polygonal (by rw [side_half]; positivity))
    (region_polygonal h).closed (region_polygonal h).closure_interior (dense_generic h)
    (fun x hx => (gen x hx).1) (fun x hx => (gen x hx).2)

end Triangle

theorem three : Four 3 := by
  have hr : Set.range (vertex 3) = {vertex 3 0, vertex 3 1, vertex 3 2} := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · simp only [mem_insert_iff, mem_singleton_iff]
      rintro (rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
  unfold Four polygon
  rw [hr]
  exact ⟨_,_,Triangle.dissect (neighbor_orientation (n := 3) le_rfl)⟩

end OddFour
