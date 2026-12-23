module

public import OddFour.Vertices
public import RegThree.Basic
public import Mathlib.Analysis.Convex.KreinMilman

@[expose] public section

/-! A third-turn symmetry cuts the regular polygon into three closed sectors.
Away from the two bounding rays, an extreme point of a sector must already
be a vertex of the polygon. On each ray we need only its two endpoints. -/

noncomputable section
open Set Filter Pentagon
open scoped Topology
open OddFour hiding Plane
namespace RegularPolygon.ThirdTurn

variable {n : ℕ}

private def θ := 2 * Real.pi / 3
private def R := linearRotate θ
private def e : Plane := !₂[1,0]

private theorem sin_pos : 0 < Real.sin θ :=
  Real.sin_pos_of_pos_of_lt_pi (by unfold θ; positivity) (by unfold θ; linarith [Real.pi_pos])

private theorem cos_eq : Real.cos θ = -1/2 := by
  rw [show θ = Real.pi - Real.pi/3 by unfold θ; ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  ring

private theorem twice (x : Plane) : R (R x) = linearRotate (-θ) x := by
  unfold R
  rw [linearRotate_add,show θ + θ = -θ + 2 * Real.pi by unfold θ; ring]
  apply Pentagon.Plane.ext <;> simp

private theorem thrice (x : Plane) : R (R (R x)) = x := by
  rw [twice (R x)]
  unfold R
  rw [linearRotate_add,neg_add_cancel]
  apply Pentagon.Plane.ext <;> simp

private theorem sum_zero (x : Plane) : x + R x + R (R x) = 0 := by
  rw [twice]
  apply Pentagon.Plane.ext <;> simp [R,cos_eq] <;> ring

private theorem rotate (hd : 3 ∣ n) {x : Plane} (hx : x ∈ polygon n) : R x ∈ polygon n := by
  apply rotate_mem hx
  obtain ⟨k,rfl⟩ := hd
  rw [pow_mul]
  have h : Complex.exp ((θ : ℂ) * Complex.I) ^ 3 = 1 := by
    rw [← Complex.exp_natCast_mul,show (↑(3 : ℕ) : ℂ) * (↑θ * Complex.I) =
      2 * ↑Real.pi * Complex.I by unfold θ; push_cast; ring]
    exact Complex.exp_two_pi_mul_I
  rw [h,one_pow]

private def wedge := {x : Plane | 0 ≤ x 1 ∧ R (R x) 1 ≤ 0}

private theorem wedge_convex : Convex ℝ wedge := by
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ a b ha hb _
  simp only [wedge,mem_ofPred_eq,map_add,map_smul,plane_add_apply,plane_smul_apply]
  exact ⟨add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy),
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx') (mul_nonpos_of_nonneg_of_nonpos hb hy')⟩

private theorem wedge_closed : IsClosed wedge :=
  (isClosed_le continuous_const (plane_continuous_coord 1)).inter
    (isClosed_le ((plane_continuous_coord 1).comp (R.continuous.comp R.continuous)) continuous_const)

-- An open constraint cannot introduce a new extreme point.
private theorem extreme_of_interior {S T : Set Plane} (hs : Convex ℝ S) (ht : Convex ℝ T)
    {x : Plane} (hx : x ∈ extremePoints ℝ (S ∩ T)) (hi : x ∈ interior T) :
    x ∈ extremePoints ℝ S := by
  obtain ⟨hm,he⟩ := (hs.inter ht).mem_extremePoints_iff_forall_add_sub.mp hx
  refine hs.mem_extremePoints_iff_forall_add_sub.mpr ⟨hm.1,?_⟩
  intro y hp hn
  have near (v : Plane) : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ T := by
    have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    exact hc.continuousAt (by simpa using (mem_interior_iff_mem_nhds.mp hi))
  obtain ⟨t,⟨hu,hv⟩,ht⟩ := (((near y).and (near (-y))).filter_mono
    nhdsWithin_le_nhds |>.and (show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc 0 1 from
      Ioc_mem_nhdsGT zero_lt_one)).exists
  have h := he (t • y)
    ⟨by simpa using hs.add_smul_sub_mem hm.1 hp (show t ∈ Icc 0 1 from ⟨ht.1.le,ht.2⟩),hu⟩
    ⟨by simpa [sub_eq_add_neg] using hs.add_smul_sub_mem hm.1 hn
          (show t ∈ Icc 0 1 from ⟨ht.1.le,ht.2⟩),by simpa [sub_eq_add_neg] using hv⟩
  exact (smul_eq_zero.mp h).resolve_left ht.1.ne'

private theorem ray {x : Plane} (hx : x ∈ polygon n) (hy : x 1 = 0) :
    x 0 ≤ 1 ∧ x = x 0 • e := by
  constructor
  · have hs : polygon n ⊆ {p : Plane | p 0 ≤ 1} := by
      apply convexHull_min
      · rintro _ ⟨i,rfl⟩; exact Real.cos_le_one _
      intro p hp q hq a b ha hb hab
      change p 0 ≤ 1 at hp
      change q 0 ≤ 1 at hq
      change a * p 0 + b * q 0 ≤ 1
      nlinarith
    exact hs hx
  · apply Pentagon.Plane.ext <;> simp [e,hy]

private theorem sector_polygonal (hn : 3 ≤ n) (hd : 3 ∣ n) :
    Polygonal (polygon n ∩ wedge) := by
  classical
  let K := polygon n ∩ wedge
  have cv : Convex ℝ (polygon n) := convex_convexHull _ _
  have cK : Convex ℝ K := cv.inter wedge_convex
  have kK : IsCompact K :=
    ((Set.finite_range (vertex n)).isCompact_convexHull ℝ).inter_right wedge_closed
  have ha : e ∈ polygon n := by
    apply subset_convexHull
    exact ⟨⟨0,by omega⟩,by apply Pentagon.Plane.ext <;> simp [vertex,e]⟩
  have hb := rotate hd ha
  have hc := rotate hd hb
  have hz : (0 : Plane) ∈ polygon n := by
    convert cv (cv ha hb (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)) hc (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num : (0:ℝ) ≤ 1/3)
        (by norm_num) using 1
    rw [show R (R e) = -(e + R e) from eq_neg_of_add_eq_zero_right (sum_zero e)]
    module
  let L := (0 : Plane) :: e :: R e :: ((finite_range (vertex n)).inter_of_left wedge).toFinset.toList
  let V := {x | x ∈ L}
  have ha' : e ∈ K := ⟨ha,le_rfl, by rw [twice]; simpa [e] using sin_pos.le⟩
  have hb' : R e ∈ K :=
    ⟨hb,by simpa [R,e] using sin_pos.le,by rw [thrice]; exact le_rfl⟩
  have hV : convexHull ℝ V ⊆ K := by
    apply convexHull_min _ cK
    intro x hx
    simp only [V,mem_ofPred_eq,L,List.mem_cons,Finset.mem_toList,Finite.mem_toFinset] at hx
    rcases hx with rfl|rfl|rfl|⟨h,h'⟩
    · exact ⟨hz,by simp [wedge]⟩
    · exact ha'
    · exact hb'
    · exact ⟨subset_convexHull ℝ _ h,h'⟩
  have radial (v : Plane) (hv : v ∈ V) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
      t • v ∈ convexHull ℝ V := by
    simpa using (convex_convexHull ℝ V).add_smul_sub_mem
      (subset_convexHull ℝ V (show (0 : Plane) ∈ V by simp [V,L]))
      (subset_convexHull ℝ V hv) (show t ∈ Icc 0 1 from ⟨ht,ht'⟩)
  have he : extremePoints ℝ K ⊆ convexHull ℝ V := by
    intro x hx
    obtain ⟨hp,h₁,h₂⟩ := hx.1
    rcases h₁.eq_or_lt with hy|hy
    · obtain ⟨ht,hx'⟩ := ray hp hy.symm
      have h : 0 ≤ x 0 := by
        rw [twice] at h₂
        simp [← hy] at h₂
        nlinarith [sin_pos]
      exact hx'.symm ▸ radial e (by simp [V,L]) _ h ht
    rcases h₂.eq_or_lt with hy'|hy'
    · obtain ⟨ht,hx'⟩ := ray (rotate hd (rotate hd hp)) hy'
      have h : 0 ≤ R (R x) 0 := by
        have h := congrArg (fun z : Plane => z 1) (congrArg R hx')
        rw [thrice] at h
        simp only [map_smul,plane_smul_apply] at h
        have hs : 0 < R e 1 := by simpa [R,e] using sin_pos
        nlinarith
      have he' := congrArg R hx'
      rw [thrice,map_smul] at he'
      exact he'.symm ▸ radial (R e) (by simp [V,L]) _ h ht
    have hi : x ∈ interior wedge := by
      have hopen : IsOpen ({p : Plane | 0 < p 1} ∩ {p | R (R p) 1 < 0}) :=
        (isOpen_lt continuous_const (plane_continuous_coord 1)).inter
          (isOpen_lt ((plane_continuous_coord 1).comp (R.continuous.comp R.continuous))
            continuous_const)
      have hs : {p : Plane | 0 < p 1} ∩ {p | R (R p) 1 < 0} ⊆ wedge :=
        fun _ h => ⟨le_of_lt h.1,le_of_lt h.2⟩
      exact interior_maximal hs hopen ⟨hy,hy'⟩
    have hv := extremePoints_convexHull_subset (extreme_of_interior cv wedge_convex hx hi)
    apply subset_convexHull ℝ V
    simp only [V,mem_ofPred_eq,L,List.mem_cons,Finset.mem_toList,Finite.mem_toFinset]
    exact .inr (.inr (.inr ⟨hv,hx.1.2⟩))
  have hK : K = convexHull ℝ V :=
    Subset.antisymm (by
      rw [← closure_convexHull_extremePoints kK cK]
      exact closure_minimal (convexHull_min he (convex_convexHull _ _))
        (isClosed_closedPolygon L)) hV
  refine ⟨[L],by simp,?_,by simpa using hK⟩
  simp only [List.mem_singleton,forall_eq]
  exact ⟨by simp [L],isClosed_closedPolygon L,
    nonempty_interior_of_triangle (p₀ := 0) (p₁ := e) (p₂ := R e)
      (by simp [L]) (by simp [L]) (by simp [L]) (by simpa [planeSide,planeDet,R,e] using sin_pos)⟩

private def turns : Fin 3 → (Plane ≃ᵢ Plane) :=
  ![IsometryEquiv.refl Plane, R.toIsometryEquiv, R.toIsometryEquiv.trans R.toIsometryEquiv]

private theorem sector_iff (hd : 3 ∣ n) (x : Plane) (i : Fin 3) :
    x ∈ turns i '' (polygon n ∩ wedge) ↔ x ∈ polygon n ∧
      ![0 ≤ x 1 ∧ R (R x) 1 ≤ 0, 0 ≤ R (R x) 1 ∧ R x 1 ≤ 0, 0 ≤ R x 1 ∧ x 1 ≤ 0] i := by
  fin_cases i
  · change x ∈ id '' (polygon n ∩ wedge) ↔ x ∈ polygon n ∧ x ∈ wedge
    rw [image_id]; rfl
  · change x ∈ R '' (polygon n ∩ wedge) ↔ x ∈ polygon n ∧ 0 ≤ R (R x) 1 ∧ R x 1 ≤ 0
    constructor
    · rintro ⟨y,⟨hy,h₁,h₂⟩,rfl⟩
      rw [thrice]
      exact ⟨rotate hd hy,h₁,h₂⟩
    · rintro ⟨hx,h₁,h₂⟩
      exact ⟨R (R x),⟨rotate hd (rotate hd hx),h₁,by rwa [thrice]⟩,thrice x⟩
  · change x ∈ (fun y => R (R y)) '' (polygon n ∩ wedge) ↔
      x ∈ polygon n ∧ 0 ≤ R x 1 ∧ x 1 ≤ 0
    constructor
    · rintro ⟨y,⟨hy,h₁,h₂⟩,rfl⟩
      rw [thrice]
      exact ⟨rotate hd (rotate hd hy),h₁,h₂⟩
    · rintro ⟨hx,h₁,h₂⟩
      exact ⟨R x,⟨rotate hd hx,h₁,by rwa [thrice]⟩,thrice x⟩

theorem dissect (hn : 3 ≤ n) (hd : 3 ∣ n) : RegThree.Three n := by
  refine ⟨polygon n ∩ wedge,turns,sector_polygonal hn hd,?_,?_⟩
  · change (⋃ i, turns i '' (polygon n ∩ wedge)) = polygon n
    ext x
    have h : x 1 + R x 1 + R (R x) 1 = 0 := congrArg (fun y : Plane => y 1) (sum_zero x)
    simp only [mem_iUnion,sector_iff hd,Fin.exists_fin_succ]
    simp
    grind
  · intro i j hij
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra h
    have ne : (0 : Plane) ≠ e := by
      intro he; have := congrArg (fun p : Plane => p 0) he; simp [e] at this
    obtain ⟨x,⟨hi,hj⟩,hx⟩ := exists_mem_open_avoiding_lines [(0,e),(0,R e),(0,R (R e))]
      (by
        have step {v : Plane} (hv : (0 : Plane) ≠ v) : (0 : Plane) ≠ R v :=
          fun h => hv (R.injective ((map_zero R).trans h))
        simp only [List.forall_mem_cons]
        exact ⟨ne,step ne,step (step ne),by simp⟩)
      (isOpen_interior.inter isOpen_interior) (Set.ne_empty_iff_nonempty.mp h)
    have hx₀ : x 1 ≠ 0 := by simpa [planeSide,planeDet,e] using hx (0,e) (by simp)
    have hx₁ : R x 1 ≠ 0 := by
      have a := hx (0,R (R e)) (by simp)
      rw [twice] at a
      simp [planeSide,planeDet,e] at a
      simp only [R,linearRotate_apply_one]
      exact fun h => a (by linarith)
    have hx₂ : R (R x) 1 ≠ 0 := by
      have a := hx (0,R e) (by simp)
      rw [twice]
      simp [planeSide,planeDet,R,e] at a ⊢
      exact fun h => a (by linarith)
    have u := ((sector_iff hd x i).mp (interior_subset hi)).2
    have v := ((sector_iff hd x j).mp (interior_subset hj)).2
    fin_cases i <;> fin_cases j <;> simp at u v hij <;> grind

end RegularPolygon.ThirdTurn
