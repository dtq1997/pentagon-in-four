import OddFour.Closure

/-! The separate case n = 3. All four copies are obtained by the three
translations and a half-turn in the midpoint dissection. -/
noncomputable section
open Set Pentagon
namespace OddFour
namespace Triangle

def region (a b c : Plane) := convexHull ℝ ({a,b,c} : Set Plane)
def half (x : Plane) := (1/2 : ℝ) • x
def mid (x y : Plane) := half (x + y)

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

theorem small_iff {a b c : Plane} (h : 0 < planeSide a b c) (x : Plane) :
    x ∈ region (half a) (half b) (half c) ↔ x + x ∈ region a b c := by
  have h' : 0 < planeSide (half a) (half b) (half c) := by rw [side_half]; positivity
  have hx : half (x+x) = x := by
    apply Pentagon.Plane.ext <;> simp [half] <;> ring
  rw [region_iff h', region_iff h]
  have hside (u v : Plane) : planeSide (half u) (half v) x = planeSide u v (x+x) / 4 := by
    simpa only [hx] using side_half u v (x+x)
  simp only [hside]
  constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;> refine ⟨?_,?_,?_⟩ <;> linarith

def corner (v : Plane) : Plane ≃ᵢ Plane := IsometryEquiv.constVAdd (half v)
def middle (a b c : Plane) : Plane ≃ᵢ Plane :=
  (IsometryEquiv.neg Plane).trans (corner (a+b+c))

def maps (a b c : Plane) : Fin 4 → (Plane ≃ᵢ Plane) :=
  ![corner a, corner b, corner c, middle a b c]

theorem corner_iff {a b c : Plane} (h : 0 < planeSide a b c) (x v : Plane) :
    x ∈ corner v '' region (half a) (half b) (half c) ↔
    x+x-v ∈ region a b c := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    change (half v + y) + (half v + y) - v ∈ region a b c
    rw [show (half v + y) + (half v + y) - v = y+y by
      apply Pentagon.Plane.ext <;> simp [half] <;> ring]
    exact (small_iff h y).mp hy
  · intro hx
    refine ⟨x - half v, (small_iff h _).mpr ?_, ?_⟩
    · rwa [show x - half v + (x - half v) = x+x-v by
        apply Pentagon.Plane.ext <;> simp [half] <;> ring]
    · change half v + (x - half v) = x
      abel

theorem middle_iff {a b c : Plane} (h : 0 < planeSide a b c) (x : Plane) :
    x ∈ middle a b c '' region (half a) (half b) (half c) ↔
    a+b+c-(x+x) ∈ region a b c := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    change a+b+c-(half (a+b+c) + -y + (half (a+b+c) + -y)) ∈ region a b c
    rw [show a+b+c-(half (a+b+c) + -y + (half (a+b+c) + -y)) = y+y by
      apply Pentagon.Plane.ext <;> simp [half] <;> ring]
    exact (small_iff h y).mp hy
  · intro hx
    refine ⟨half (a+b+c) - x, (small_iff h _).mpr ?_, ?_⟩
    · rwa [show half (a+b+c) - x + (half (a+b+c) - x) = a+b+c-(x+x) by
        apply Pentagon.Plane.ext <;> simp [half] <;> ring]
    · change half (a+b+c) + -(half (a+b+c) - x) = x
      abel


private theorem side_corner (u v x w : Plane) :
    planeSide u v (x+x-w) = 2*planeSide u v x - planeSide u v w := by
  simp only [planeSide, planeDet, plane_add_apply, plane_sub_apply]
  ring

private theorem side_center (u v a b c x : Plane) :
    planeSide u v (a+b+c-(x+x)) =
    planeSide u v a + planeSide u v b + planeSide u v c - 2 * planeSide u v x := by
  simp only [planeSide, planeDet, plane_add_apply, plane_sub_apply]
  ring

private theorem side_mid (a b c x : Plane) :
    4 * planeSide (mid a b) (mid a c) x = 2 * planeSide b c x - planeSide a b c := by
  simp only [planeSide, planeDet, mid, half, plane_smul_apply, plane_add_apply, plane_sub_apply]
  ring

private theorem mid_ne {a b c : Plane} (h : 0 < planeSide a b c) :
    mid a b ≠ mid a c := by
  intro e
  have hh := side_mid a b c b
  rw [e, planeSide_self_left] at hh
  have h0 : planeSide (mid a c) (mid a c) b = 0 := by simp [planeSide,planeDet]
  rw [h0] at hh
  linarith

def generic (a b c : Plane) : Set Plane :=
  {x | 2 * planeSide b c x ≠ planeSide a b c ∧
       2 * planeSide c a x ≠ planeSide a b c ∧
       2 * planeSide a b x ≠ planeSide a b c}

theorem dense_generic {a b c : Plane} (h : 0 < planeSide a b c) : Dense (generic a b c) := by
  have hb := (planeSide_cycle a b c).symm
  have hc := (planeSide_cycle b c a).symm.trans hb
  rw [dense_iff_inter_open]
  intro U hu hn
  obtain ⟨x,hx,hlines⟩ := exists_mem_open_avoiding_lines
      [(mid a b,mid a c),(mid b c,mid b a),(mid c a,mid c b)] (by
        simp only [List.forall_mem_cons]
        exact ⟨mid_ne h, mid_ne (hb.symm ▸ h), mid_ne (hc.symm ▸ h), by simp⟩) hu hn
  simp only [List.forall_mem_cons] at hlines
  obtain ⟨ha,hb',hc',_⟩ := hlines
  refine ⟨x, hx, ?_, ?_, ?_⟩
  · intro e; apply ha; linarith [side_mid a b c x]
  · intro e; apply hb'; linarith [side_mid b c a x]
  · intro e; apply hc'; linarith [side_mid c a b x]

set_option maxHeartbeats 800000 in
private theorem weights (p : Fin 4 → Prop) (x y z d : ℝ) (h : 0 < d) (hs : x+y+z=d)
    (ha : p 0 ↔ 0 ≤ 2*x-d ∧ 0 ≤ 2*y ∧ 0 ≤ 2*z)
    (hb : p 1 ↔ 0 ≤ 2*x ∧ 0 ≤ 2*y-d ∧ 0 ≤ 2*z)
    (hc : p 2 ↔ 0 ≤ 2*x ∧ 0 ≤ 2*y ∧ 0 ≤ 2*z-d)
    (hm : p 3 ↔ 0 ≤ d-2*x ∧ 0 ≤ d-2*y ∧ 0 ≤ d-2*z)
    (hx : 2*x ≠ d) (hy : 2*y ≠ d) (hz : 2*z ≠ d) :
    ((0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z) ↔ ∃ i, p i) ∧ ∀ i j, p i → p j → i=j := by
  have cases4 (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  constructor
  · constructor
    · rintro ⟨u,v,w⟩
      by_cases h₀ : d ≤ 2*x
      · exact ⟨0,ha.mpr ⟨by linarith, by linarith, by linarith⟩⟩
      by_cases h₁ : d ≤ 2*y
      · exact ⟨1,hb.mpr ⟨by linarith, by linarith, by linarith⟩⟩
      by_cases h₂ : d ≤ 2*z
      · exact ⟨2,hc.mpr ⟨by linarith, by linarith, by linarith⟩⟩
      exact ⟨3,hm.mpr ⟨by linarith, by linarith, by linarith⟩⟩
    · rintro ⟨i,hi⟩
      rcases cases4 i with rfl|rfl|rfl|rfl <;> simp only [ha,hb,hc,hm] at hi <;>
        obtain ⟨u,v,w⟩ := hi <;> exact ⟨by linarith, by linarith, by linarith⟩
  · intro i j hi hj
    rcases cases4 i with rfl|rfl|rfl|rfl <;> rcases cases4 j with rfl|rfl|rfl|rfl <;> try rfl
    all_goals
      simp only [ha,hb,hc,hm] at hi hj
      obtain ⟨u,v,w⟩ := hi
      obtain ⟨u₂,v₂,w₂⟩ := hj
      exfalso
      first | apply hx; linarith | apply hy; linarith | apply hz; linarith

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
      rw [show x ∈ corner a '' p ↔ _ from corner_iff h x a, region_iff h]
      simp only [side_corner, planeSide_self_left, planeSide_self_right, hb, sub_zero]
    · change x ∈ corner b '' p ↔ _
      rw [show x ∈ corner b '' p ↔ _ from corner_iff h x b, region_iff h]
      simp only [side_corner, planeSide_self_left, planeSide_self_right, hc, sub_zero]
    · change x ∈ corner c '' p ↔ _
      rw [show x ∈ corner c '' p ↔ _ from corner_iff h x c, region_iff h]
      simp only [side_corner, planeSide_self_left, planeSide_self_right, sub_zero]
    · change x ∈ middle a b c '' p ↔ _
      rw [show x ∈ middle a b c '' p ↔ _ from middle_iff h x, region_iff h]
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
  have h : 0 < planeSide (vertex 3 0) (vertex 3 1) (vertex 3 2) := by
    have h₁ : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    have h₂ : 2 * Real.pi * 2 / 3 = 2 * Real.pi - (2 * Real.pi / 3) := by ring
    norm_num [vertex, planeSide, planeDet, plane_sub_apply, h₂, Real.cos_two_pi_sub,
      Real.sin_two_pi_sub, h₁, Real.cos_pi_sub, Real.sin_pi_sub, Real.sin_pi_div_three,
      Real.cos_pi_div_three]
    linarith [Real.sqrt_pos_of_pos (show (0:ℝ) < 3 by norm_num)]
  unfold Four polygon
  rw [hr]
  exact ⟨_,_,Triangle.dissect h⟩

end OddFour
