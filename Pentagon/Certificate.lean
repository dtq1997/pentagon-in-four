module

public import Pentagon.Core
public import Pentagon.Geometry

@[expose] public section

/-!
# Geometric Soundness Theorems for the Dissection Certificate

This module proves the full geometric soundness in `Plane = EuclideanSpace ℝ (Fin 2)` of the
Mathlib-free computable certificate verifier `checkFullDissection` from `Pentagon.Core`:
1. Every transformed cell is a non-degenerate closed convex polygon contained in `regularPentagon`.
2. `regularPentagon` equals the union `⋃ i : Fin 4, partOf atoms i` pointwise (including boundaries).
3. The topological interiors `interior (partOf atoms i)` (`i : Fin 4`), as well as the topological
   interiors of all individual cells across all four parts, are pairwise disjoint.
-/

namespace Pentagon

theorem nthOpt_mem {α : Type _} :
    ∀ (xs : List α) (n : Nat) {v : α}, nthOpt xs n = some v → v ∈ xs
  | [], _, _, h => by simp [nthOpt] at h
  | x :: _, 0, _, h => by simp [nthOpt] at h; subst h; exact List.mem_cons_self
  | _ :: xs, n + 1, _, h => List.mem_cons_of_mem _ (nthOpt_mem xs n h)

theorem mem_iff_exists_nthOpt {α : Type*} :
    ∀ (xs : List α) (v : α), v ∈ xs ↔ ∃ n : Nat, nthOpt xs n = some v
  | [], v => by simp [nthOpt]
  | x :: xs, v => by
    simp only [List.mem_cons]
    constructor
    · rintro (rfl | hmem)
      · exact ⟨0, rfl⟩
      · obtain ⟨n, hn⟩ := (mem_iff_exists_nthOpt xs v).mp hmem
        exact ⟨n + 1, hn⟩
    · rintro ⟨n, hn⟩
      cases n with
      | zero =>
        simp only [nthOpt, Option.some.injEq] at hn
        exact Or.inl hn.symm
      | succ n =>
        exact Or.inr ((mem_iff_exists_nthOpt xs v).mpr ⟨n, hn⟩)

theorem nthOpt_lt_length {α : Type*} :
    ∀ (xs : List α) (n : Nat) {v : α}, nthOpt xs n = some v → n < xs.length
  | [], _, _, h => by simp [nthOpt] at h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: xs, n + 1, _, h => Nat.succ_lt_succ (nthOpt_lt_length xs n h)

theorem nthOpt_append_left {α : Type*} :
    ∀ (xs ys : List α) (n : Nat), n < xs.length → nthOpt (xs ++ ys) n = nthOpt xs n
  | [], _, _, h => by simp at h
  | x :: _, _, 0, _ => rfl
  | _ :: xs, ys, n + 1, h => nthOpt_append_left xs ys n (Nat.lt_of_succ_lt_succ h)

theorem nthOpt_append_right {α : Type*} :
    ∀ (xs ys : List α) (n : Nat), xs.length ≤ n → nthOpt (xs ++ ys) n = nthOpt ys (n - xs.length)
  | [], ys, n, _ => by simp
  | _ :: xs, ys, 0, h => by simp at h
  | _ :: xs, ys, n + 1, h => by
    simp only [List.cons_append, nthOpt, List.length_cons, Nat.succ_sub_succ_eq_sub]
    exact nthOpt_append_right xs ys n (Nat.le_of_succ_le_succ h)

theorem nthOpt_map {α β : Type*} (f : α → β) :
    ∀ (xs : List α) (n : Nat), nthOpt (xs.map f) n = (nthOpt xs n).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, n + 1 => nthOpt_map f xs n

/-- Structural enumeration helper removed (now in Pentagon.Core). -/
theorem enumerateFrom_ge {α : Type _} :
    ∀ (xs : List α) (n k : Nat) (c : α), (k, c) ∈ enumerateFrom n xs → n ≤ k
  | [], _, _, _, h => by simp [enumerateFrom] at h
  | _ :: xs, n, k, c, h => by
    simp only [enumerateFrom, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩ | hmem
    · exact le_rfl
    · exact Nat.le_of_succ_le (enumerateFrom_ge xs (n + 1) k c hmem)

theorem mem_enumerateFrom_iff {α : Type*} :
    ∀ (xs : List α) (n k : Nat) (c : α),
      (k, c) ∈ enumerateFrom n xs ↔ n ≤ k ∧ nthOpt xs (k - n) = some c
  | [], n, k, c => by simp [enumerateFrom, nthOpt]
  | x :: xs, n, k, c => by
    simp only [enumerateFrom, List.mem_cons, Prod.mk.injEq]
    by_cases hkn : k = n
    · subst hkn
      simp only [le_rfl, Nat.sub_self, nthOpt, Option.some.injEq, true_and]
      constructor
      · rintro (hcx | hmem)
        · exact hcx.symm
        · exact absurd (enumerateFrom_ge xs (k + 1) k c hmem) (by omega)
      · intro hxc
        exact Or.inl hxc.symm
    · constructor
      · rintro (⟨h1, _⟩ | hmem)
        · exact absurd h1 hkn
        · obtain ⟨hle, hnth⟩ := (mem_enumerateFrom_iff xs (n + 1) k c).mp hmem
          have hsub : k - n = (k - (n + 1)) + 1 := by omega
          rw [hsub]
          exact ⟨by omega, hnth⟩
      · rintro ⟨hle, hnth⟩
        right
        refine (mem_enumerateFrom_iff xs (n + 1) k c).mpr ⟨by omega, ?_⟩
        have hsub : k - n = (k - (n + 1)) + 1 := by omega
        rwa [hsub] at hnth

theorem mem_enumerateFrom_zero {α : Type _} (xs : List α) (k : Nat) (c : α) :
    (k, c) ∈ enumerateFrom 0 xs ↔ nthOpt xs k = some c := by
  simpa using mem_enumerateFrom_iff xs 0 k c

/-! ### Geometric Objects Associated with `atoms` -/

noncomputable def prototypePolygonsOf (atoms : List (List QPoint)) : List (List Plane) :=
  atoms.map evalPoly

noncomputable def prototypePartOf (atoms : List (List QPoint)) : Set Plane :=
  ⋃ poly ∈ prototypePolygonsOf atoms, closedPolygon poly

noncomputable def partOf (atoms : List (List QPoint)) (i : Fin 4) : Set Plane :=
  ⋃ poly ∈ prototypePolygonsOf atoms, closedPolygon (poly.map (partIsometry i))

theorem partOf_eq_image_prototypePartOf (atoms : List (List QPoint)) (i : Fin 4) :
    partOf atoms i = (partIsometry i) '' (prototypePartOf atoms) := by
  unfold partOf prototypePartOf
  rw [Set.image_iUnion]
  congr 1
  funext poly
  rw [Set.image_iUnion]
  congr 1
  funext _
  exact (image_affine_closedPolygon (partAffineIsometry i) poly).symm

theorem closedPolygon_transformAtom (i : Fin 4) (atom : List QPoint) :
    closedPolygon (evalPoly (transformAtom i atom)) =
      closedPolygon ((evalPoly atom).map (partIsometry i)) := by
  have horient : closedPolygon (evalPoly (transformAtom i atom)) =
      closedPolygon (evalPoly (atom.map (qTransform i))) := by
    dsimp only [transformAtom, orientCell]
    split_ifs
    · unfold evalPoly
      rw [List.map_reverse, closedPolygon_reverse]
    · rfl
  rw [horient]
  congr 1
  unfold evalPoly
  rw [List.map_map, List.map_map]
  congr 1
  funext w
  exact (partIsometry_evalPoint i w).symm

/-! ### Soundness of Sub-Checks -/

theorem checkInTriangle_sound {S : Set Plane} {p0 p1 p2 u : QPoint}
    (hp0 : evalPoint p0 ∈ S) (hp1 : evalPoint p1 ∈ S) (hp2 : evalPoint p2 ∈ S)
    (h : checkInTriangle p0 p1 p2 u = true) :
    evalPoint u ∈ convexHull ℝ S := by
  unfold checkInTriangle at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hΔ, h0⟩, h1⟩, h2⟩
  exact mem_convexHull_of_triangle_sides hp0 hp1 hp2
    (planeSide_evalPoint_pos hΔ)
    (planeSide_evalPoint_nonneg h0)
    (planeSide_evalPoint_nonneg h1)
    (planeSide_evalPoint_nonneg h2)

theorem checkPointInPentagon_sound {u : QPoint} (h : checkPointInPentagon u = true) :
    evalPoint u ∈ regularPentagon := by
  unfold checkPointInPentagon at h
  simp only [Bool.or_eq_true] at h
  have hv : ∀ k : Fin 5, evalPoint (qPentagon k) ∈ Set.range pentagonVertex :=
    fun k => ⟨k, (evalPoint_qPentagon k).symm⟩
  rcases h with (h1 | h2) | h3
  · exact checkInTriangle_sound (hv 0) (hv 1) (hv 2) h1
  · exact checkInTriangle_sound (hv 0) (hv 2) (hv 3) h2
  · exact checkInTriangle_sound (hv 0) (hv 3) (hv 4) h3

theorem checkInCellFan_sound {u : QPoint} {cell : List QPoint} {fanIdx : Nat}
    (h : checkInCellFan u cell fanIdx = true) :
    evalPoint u ∈ closedPolygon (evalPoly cell) := by
  unfold checkInCellFan at h
  cases h0 : nthOpt cell 0 with
  | none => simp [h0] at h
  | some p0 =>
    cases h1 : nthOpt cell fanIdx with
    | none => simp [h0, h1] at h
    | some p1 =>
      cases h2 : nthOpt cell (fanIdx + 1) with
      | none => simp [h0, h1, h2] at h
      | some p2 =>
        simp only [h0, h1, h2] at h
        have hp0 : evalPoint p0 ∈ {p | p ∈ evalPoly cell} :=
          List.mem_map_of_mem (nthOpt_mem cell 0 h0)
        have hp1 : evalPoint p1 ∈ {p | p ∈ evalPoly cell} :=
          List.mem_map_of_mem (nthOpt_mem cell fanIdx h1)
        have hp2 : evalPoint p2 ∈ {p | p ∈ evalPoly cell} :=
          List.mem_map_of_mem (nthOpt_mem cell (fanIdx + 1) h2)
        exact checkInTriangle_sound hp0 hp1 hp2 h

theorem checkCellValid_sound {poly : List QPoint} (h : checkCellValid poly = true) :
    3 ≤ (evalPoly poly).length ∧
    (interior (closedPolygon (evalPoly poly))).Nonempty ∧
    closedPolygon (evalPoly poly) ⊆ regularPentagon := by
  unfold checkCellValid at h
  cases poly with
  | nil => simp at h
  | cons p0 rest1 =>
    cases rest1 with
    | nil => simp at h
    | cons p1 rest2 =>
      cases rest2 with
      | nil => simp at h
      | cons p2 rest3 =>
        simp only [Bool.and_eq_true, List.all_eq_true] at h
        rcases h with ⟨⟨hΔ, _⟩, hinPent⟩
        refine ⟨by simp [evalPoly], ?_, ?_⟩
        · have hp0 : evalPoint p0 ∈ {p | p ∈ evalPoly (p0 :: p1 :: p2 :: rest3)} := by
            simp [evalPoly]
          have hp1 : evalPoint p1 ∈ {p | p ∈ evalPoly (p0 :: p1 :: p2 :: rest3)} := by
            simp [evalPoly]
          have hp2 : evalPoint p2 ∈ {p | p ∈ evalPoly (p0 :: p1 :: p2 :: rest3)} := by
            simp [evalPoly]
          exact nonempty_interior_of_triangle hp0 hp1 hp2 (planeSide_evalPoint_pos hΔ)
        · refine convexHull_min ?_ (convex_convexHull ℝ _)
          rintro x hx
          rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
          exact checkPointInPentagon_sound (hinPent w hw)

theorem checkEdgeAlign_nonneg {ctx : List (QPoint × QPoint)} {u v : QPoint} {ea : EdgeAlign}
    {x : Plane}
    (h : checkEdgeAlign ctx u v ea = true)
    (hctx : ∀ l ∈ ctx, 0 ≤ planeSide (evalPoint l.1) (evalPoint l.2) x) :
    0 ≤ planeSide (evalPoint u) (evalPoint v) x := by
  unfold checkEdgeAlign at h
  cases hnth : nthOpt ctx ea.lineIdx with
  | none => simp [hnth] at h
  | some AB =>
    rcases AB with ⟨A, B⟩
    simp only [hnth, Bool.and_eq_true, ztauEq_iff, intLt_iff, qpointEq_iff] at h
    rcases h with ⟨⟨⟨hcol, hd⟩, hn⟩, hvec⟩
    have hAB_mem : (A, B) ∈ ctx := nthOpt_mem ctx ea.lineIdx hnth
    have hAB_x : 0 ≤ planeSide (evalPoint A) (evalPoint B) x := hctx (A, B) hAB_mem
    have hvecR : (ea.d : ℝ) • (evalPoint v - evalPoint u) =
        evalZTau ea.n • (evalPoint B - evalPoint A) := by
      rw [← evalPoint_sub, ← evalPoint_smul_int, hvec, evalPoint_smul_ztau, evalPoint_sub]
    have halign := planeSide_edge_align (planeSide_evalPoint_eq_zero hcol) hvecR x
    have hdR : (0 : ℝ) < (ea.d : ℝ) := by exact_mod_cast hd
    have hnR : 0 < evalZTau ea.n := evalZTau_pos_of_isPos hn
    have hrhs : 0 ≤ evalZTau ea.n * planeSide (evalPoint A) (evalPoint B) x :=
      mul_nonneg hnR.le hAB_x
    rw [← halign] at hrhs
    exact nonneg_of_mul_nonneg_right hrhs hdR

theorem checkEdgeAlign_pos {ctx : List (QPoint × QPoint)} {u v : QPoint} {ea : EdgeAlign}
    {x : Plane}
    (h : checkEdgeAlign ctx u v ea = true)
    (hctx : ∀ l ∈ ctx, 0 < planeSide (evalPoint l.1) (evalPoint l.2) x) :
    0 < planeSide (evalPoint u) (evalPoint v) x := by
  unfold checkEdgeAlign at h
  cases hnth : nthOpt ctx ea.lineIdx with
  | none => simp [hnth] at h
  | some AB =>
    rcases AB with ⟨A, B⟩
    simp only [hnth, Bool.and_eq_true, ztauEq_iff, intLt_iff, qpointEq_iff] at h
    rcases h with ⟨⟨⟨hcol, hd⟩, hn⟩, hvec⟩
    have hAB_mem : (A, B) ∈ ctx := nthOpt_mem ctx ea.lineIdx hnth
    have hAB_x : 0 < planeSide (evalPoint A) (evalPoint B) x := hctx (A, B) hAB_mem
    have hvecR : (ea.d : ℝ) • (evalPoint v - evalPoint u) =
        evalZTau ea.n • (evalPoint B - evalPoint A) := by
      rw [← evalPoint_sub, ← evalPoint_smul_int, hvec, evalPoint_smul_ztau, evalPoint_sub]
    have halign := planeSide_edge_align (planeSide_evalPoint_eq_zero hcol) hvecR x
    have hdR : (0 : ℝ) < (ea.d : ℝ) := by exact_mod_cast hd
    have hnR : 0 < evalZTau ea.n := evalZTau_pos_of_isPos hn
    have hrhs : 0 < evalZTau ea.n * planeSide (evalPoint A) (evalPoint B) x :=
      mul_pos hnR hAB_x
    rw [← halign] at hrhs
    exact pos_of_mul_pos_right hrhs hdR.le

theorem checkSepPair_sound {P Q u0 u1 u2 : QPoint} {otherCell : List QPoint} {x : Plane}
    (hsep : checkSepPair P Q u0 u1 u2 otherCell = true)
    (hΔ : 0 < planeSide (evalPoint u0) (evalPoint u1) (evalPoint u2))
    (hs12 : 0 < planeSide (evalPoint u1) (evalPoint u2) x)
    (hs20 : 0 < planeSide (evalPoint u2) (evalPoint u0) x)
    (hs01 : 0 < planeSide (evalPoint u0) (evalPoint u1) x) :
    x ∉ closedPolygon (evalPoly otherCell) := by
  unfold checkSepPair at hsep
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at hsep
  rcases hsep with ⟨⟨⟨⟨hu0_nn, hu1_nn⟩, hu2_nn⟩, hpos_any⟩, hother⟩
  let U0 := evalPoint u0
  let U1 := evalPoint u1
  let U2 := evalPoint u2
  let Δ := planeSide U0 U1 U2
  have hΔ' : 0 < Δ := hΔ
  let c0 := planeSide U1 U2 x / Δ
  let c1 := planeSide U2 U0 x / Δ
  let c2 := planeSide U0 U1 x / Δ
  have hc0 : 0 < c0 := div_pos hs12 hΔ'
  have hc1 : 0 < c1 := div_pos hs20 hΔ'
  have hc2 : 0 < c2 := div_pos hs01 hΔ'
  have hcsum : c0 + c1 + c2 = 1 := by
    dsimp [c0, c1, c2, Δ]
    rw [← add_div, ← add_div, cramer_weights_sum, div_self hΔ.ne']
  have hx_eq : x = c0 • U0 + c1 • U1 + c2 • U2 := by
    have hcomb : planeSide U1 U2 x • U0 + planeSide U2 U0 x • U1 + planeSide U0 U1 x • U2 = Δ • x :=
      cramer_weights_comb U0 U1 U2 x
    have := congr_arg (fun v : Plane => Δ⁻¹ • v) hcomb
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hΔ'.ne', one_smul] at this
    simpa [c0, c1, c2, div_eq_inv_mul] using this.symm
  have hs0 : 0 ≤ planeSide (evalPoint P) (evalPoint Q) U0 := planeSide_evalPoint_nonneg hu0_nn
  have hs1 : 0 ≤ planeSide (evalPoint P) (evalPoint Q) U1 := planeSide_evalPoint_nonneg hu1_nn
  have hs2 : 0 ≤ planeSide (evalPoint P) (evalPoint Q) U2 := planeSide_evalPoint_nonneg hu2_nn
  have hPQ_x : 0 < planeSide (evalPoint P) (evalPoint Q) x := by
    rw [hx_eq, planeSide_affine_comb3 (evalPoint P) (evalPoint Q) U0 U1 U2 c0 c1 c2 hcsum]
    rcases hpos_any with (hp0 | hp1) | hp2
    · have := mul_pos hc0 (planeSide_evalPoint_pos hp0)
      have := mul_nonneg hc1.le hs1
      have := mul_nonneg hc2.le hs2
      linarith
    · have := mul_nonneg hc0.le hs0
      have := mul_pos hc1 (planeSide_evalPoint_pos hp1)
      have := mul_nonneg hc2.le hs2
      linarith
    · have := mul_nonneg hc0.le hs0
      have := mul_nonneg hc1.le hs1
      have := mul_pos hc2 (planeSide_evalPoint_pos hp2)
      linarith
  intro hx_mem
  have hQP_nonneg : 0 ≤ planeSide (evalPoint Q) (evalPoint P) x := by
    refine planeSide_nonneg_on_convexHull (evalPoint Q) (evalPoint P) ?_ x hx_mem
    intro z hz
    rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
    exact planeSide_evalPoint_nonneg (hother w hw)
  rw [planeSide_anticomm] at hQP_nonneg
  linarith

theorem checkLeafSep_sound {u0 u1 u2 : QPoint} {otherCell : List QPoint} {x : Plane}
    (hsep : checkLeafSep u0 u1 u2 otherCell = true)
    (hΔ : 0 < planeSide (evalPoint u0) (evalPoint u1) (evalPoint u2))
    (hs12 : 0 < planeSide (evalPoint u1) (evalPoint u2) x)
    (hs20 : 0 < planeSide (evalPoint u2) (evalPoint u0) x)
    (hs01 : 0 < planeSide (evalPoint u0) (evalPoint u1) x) :
    x ∉ closedPolygon (evalPoly otherCell) := by
  unfold checkLeafSep at hsep
  simp only [Bool.or_eq_true, List.any_eq_true] at hsep
  rcases hsep with ((h1 | h2) | h3) | ⟨e, _, he⟩
  · exact checkSepPair_sound h1 hΔ hs12 hs20 hs01
  · exact checkSepPair_sound h2 hΔ hs12 hs20 hs01
  · exact checkSepPair_sound h3 hΔ hs12 hs20 hs01
  · exact checkSepPair_sound he hΔ hs12 hs20 hs01

/-! ### BSP Tree Coverage and Interior Uniqueness Theorems -/

theorem splitLines_proper :
    ∀ {tree : BspTree} {ctx : List (QPoint × QPoint)} {surv : List (Nat × List QPoint)},
      checkBsp ctx surv tree = true →
      ∀ l ∈ tree.splitLines, evalPoint l.1 ≠ evalPoint l.2
  | .leaf .., _, _, _, l, hl => by simp [BspTree.splitLines] at hl
  | .split a b left right, ctx, surv, h, l, hl => by
    simp only [checkBsp, Bool.and_eq_true, Bool.not_eq_true', qpointEq_false_iff] at h
    rcases h with ⟨hab, hleft, hright⟩
    simp only [BspTree.splitLines, List.mem_cons, List.mem_append] at hl
    rcases hl with rfl | hmem_l | hmem_r
    · exact fun heq => hab (evalPoint_injective heq)
    · exact splitLines_proper hleft l hmem_l
    · exact splitLines_proper hright l hmem_r

/-- Coverage Theorem: every point `x : Plane` satisfying all active context half-planes
lies in `closedPolygon (evalPoly ownerCell)` for some `(owner, ownerCell) ∈ surv`. -/
theorem checkBsp_coverage :
    ∀ (tree : BspTree) (ctx : List (QPoint × QPoint)) (surv : List (Nat × List QPoint))
      (x : Plane),
      checkBsp ctx surv tree = true →
      (∀ l ∈ ctx, 0 ≤ planeSide (evalPoint l.1) (evalPoint l.2) x) →
      ∃ p ∈ surv, x ∈ closedPolygon (evalPoly p.2)
  | .split a b left right, ctx, surv, x, hcheck, hctx => by
    simp only [checkBsp, Bool.and_eq_true] at hcheck
    rcases hcheck with ⟨_, hleft, hright⟩
    rcases le_total 0 (planeSide (evalPoint a) (evalPoint b) x) with hpos | hneg
    · have hctx_l : ∀ l ∈ (a, b) :: ctx, 0 ≤ planeSide (evalPoint l.1) (evalPoint l.2) x := by
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hm
        · exact hpos
        · exact hctx l hm
      obtain ⟨p, hp_mem, hx_p⟩ := checkBsp_coverage left ((a, b) :: ctx) _ x hleft hctx_l
      exact ⟨p, (List.mem_filter.mp hp_mem).1, hx_p⟩
    · have hba : 0 ≤ planeSide (evalPoint b) (evalPoint a) x := by
        rw [planeSide_anticomm]; linarith
      have hctx_r : ∀ l ∈ (b, a) :: ctx, 0 ≤ planeSide (evalPoint l.1) (evalPoint l.2) x := by
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hm
        · exact hba
        · exact hctx l hm
      obtain ⟨p, hp_mem, hx_p⟩ := checkBsp_coverage right ((b, a) :: ctx) _ x hright hctx_r
      exact ⟨p, (List.mem_filter.mp hp_mem).1, hx_p⟩
  | .leaf owner u0 u1 u2 e01 e12 e20 f0 f1 f2, ctx, surv, x, hcheck, hctx => by
    simp only [checkBsp, Bool.and_eq_true] at hcheck
    rcases hcheck with ⟨⟨⟨⟨hΔ, he01⟩, he12⟩, he20⟩, hfind_part⟩
    cases hfind : surv.find? (fun p => Nat.beq p.1 owner) with
    | none => simp [hfind] at hfind_part
    | some pair =>
      rcases pair with ⟨idx, ownerCell⟩
      simp only [hfind, Bool.and_eq_true] at hfind_part
      rcases hfind_part with ⟨⟨⟨hf0, hf1⟩, hf2⟩, _⟩
      have hmem_surv : (idx, ownerCell) ∈ surv := List.mem_of_find?_eq_some hfind
      have hu0 : evalPoint u0 ∈ closedPolygon (evalPoly ownerCell) := checkInCellFan_sound hf0
      have hu1 : evalPoint u1 ∈ closedPolygon (evalPoly ownerCell) := checkInCellFan_sound hf1
      have hu2 : evalPoint u2 ∈ closedPolygon (evalPoly ownerCell) := checkInCellFan_sound hf2
      have hx_tri : x ∈ convexHull ℝ (closedPolygon (evalPoly ownerCell)) :=
        mem_convexHull_of_triangle_sides hu0 hu1 hu2
          (planeSide_evalPoint_pos hΔ)
          (checkEdgeAlign_nonneg he12 hctx)
          (checkEdgeAlign_nonneg he20 hctx)
          (checkEdgeAlign_nonneg he01 hctx)
      unfold closedPolygon at hx_tri
      rw [(convex_convexHull ℝ _).convexHull_eq] at hx_tri
      exact ⟨(idx, ownerCell), hmem_surv, hx_tri⟩

/-- Uniqueness Theorem off Split Lines: any point `y` strictly inside all context half-planes
and avoiding all tree split lines belongs to at most one cell index `owner` in `surv`. -/
theorem checkBsp_uniqueness :
    ∀ (tree : BspTree) (ctx : List (QPoint × QPoint)) (surv : List (Nat × List QPoint))
      (y : Plane),
      checkBsp ctx surv tree = true →
      (∀ l ∈ ctx, 0 < planeSide (evalPoint l.1) (evalPoint l.2) y) →
      (∀ l ∈ tree.splitLines, planeSide (evalPoint l.1) (evalPoint l.2) y ≠ 0) →
      ∃ owner : Nat, ∀ p ∈ surv, p.1 ≠ owner → y ∉ closedPolygon (evalPoly p.2)
  | .split a b left right, ctx, surv, y, hcheck, hctx, havoid => by
    simp only [checkBsp, Bool.and_eq_true] at hcheck
    rcases hcheck with ⟨_, hleft, hright⟩
    have hab_ne : planeSide (evalPoint a) (evalPoint b) y ≠ 0 :=
      havoid (a, b) List.mem_cons_self
    have havoid_l : ∀ l ∈ left.splitLines, planeSide (evalPoint l.1) (evalPoint l.2) y ≠ 0 :=
      fun l hl => havoid l (List.mem_cons_of_mem _ (List.mem_append_left _ hl))
    have havoid_r : ∀ l ∈ right.splitLines, planeSide (evalPoint l.1) (evalPoint l.2) y ≠ 0 :=
      fun l hl => havoid l (List.mem_cons_of_mem _ (List.mem_append_right _ hl))
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · have hba_pos : 0 < planeSide (evalPoint b) (evalPoint a) y := by
        rw [planeSide_anticomm]; linarith
      have hctx_r : ∀ l ∈ (b, a) :: ctx, 0 < planeSide (evalPoint l.1) (evalPoint l.2) y := by
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hm
        · exact hba_pos
        · exact hctx l hm
      obtain ⟨owner, howner⟩ :=
        checkBsp_uniqueness right ((b, a) :: ctx) _ y hright hctx_r havoid_r
      refine ⟨owner, fun p hp hne => ?_⟩
      by_cases hdrop : dropRight a b p.2 = true
      · intro hy_mem
        unfold dropRight at hdrop
        simp only [List.all_eq_true] at hdrop
        have hge : 0 ≤ planeSide (evalPoint a) (evalPoint b) y := by
          refine planeSide_nonneg_on_convexHull (evalPoint a) (evalPoint b) ?_ y hy_mem
          intro z hz
          rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
          exact planeSide_evalPoint_nonneg (hdrop w hw)
        linarith
      · have hmem_r : p ∈ surv.filter (fun q => !dropRight a b q.2) := by
          rw [List.mem_filter]
          exact ⟨hp, by simp [hdrop]⟩
        exact howner p hmem_r hne
    · have hctx_l : ∀ l ∈ (a, b) :: ctx, 0 < planeSide (evalPoint l.1) (evalPoint l.2) y := by
        intro l hl
        rcases List.mem_cons.mp hl with rfl | hm
        · exact hgt
        · exact hctx l hm
      obtain ⟨owner, howner⟩ :=
        checkBsp_uniqueness left ((a, b) :: ctx) _ y hleft hctx_l havoid_l
      refine ⟨owner, fun p hp hne => ?_⟩
      by_cases hdrop : dropLeft a b p.2 = true
      · intro hy_mem
        unfold dropLeft at hdrop
        simp only [List.all_eq_true] at hdrop
        have hge : 0 ≤ planeSide (evalPoint b) (evalPoint a) y := by
          refine planeSide_nonneg_on_convexHull (evalPoint b) (evalPoint a) ?_ y hy_mem
          intro z hz
          rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
          exact planeSide_evalPoint_nonneg (hdrop w hw)
        rw [planeSide_anticomm] at hge
        linarith
      · have hmem_l : p ∈ surv.filter (fun q => !dropLeft a b q.2) := by
          rw [List.mem_filter]
          exact ⟨hp, by simp [hdrop]⟩
        exact howner p hmem_l hne
  | .leaf owner u0 u1 u2 e01 e12 e20 f0 f1 f2, ctx, surv, y, hcheck, hctx, _ => by
    simp only [checkBsp, Bool.and_eq_true] at hcheck
    rcases hcheck with ⟨⟨⟨⟨hΔ, he01⟩, he12⟩, he20⟩, hfind_part⟩
    cases hfind : surv.find? (fun p => Nat.beq p.1 owner) with
    | none => simp [hfind] at hfind_part
    | some pair =>
      rcases pair with ⟨idx, ownerCell⟩
      simp only [hfind, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        Nat.beq_eq] at hfind_part
      rcases hfind_part with ⟨⟨⟨_, _⟩, _⟩, hseps⟩
      refine ⟨owner, fun p hp hne => ?_⟩
      rcases hseps p hp with heq | hsep
      · exact absurd heq hne
      · exact checkLeafSep_sound hsep
          (planeSide_evalPoint_pos hΔ)
          (checkEdgeAlign_pos he12 hctx)
          (checkEdgeAlign_pos he20 hctx)
          (checkEdgeAlign_pos he01 hctx)

/-! ### Pentagon Context Lemmas and Full Dissection Soundness -/

theorem initPentagonCtx_proper :
    ∀ l ∈ initPentagonCtx, evalPoint l.1 ≠ evalPoint l.2 := by
  have hdec : initPentagonCtx.all (fun l => decide (l.1 ≠ l.2)) = true := by decide
  simp only [List.all_eq_true, decide_eq_true_eq] at hdec
  intro l hl heq
  exact hdec l hl (evalPoint_injective heq)

theorem regularPentagon_satisfies_initCtx {x : Plane} (hx : x ∈ regularPentagon) :
    ∀ l ∈ initPentagonCtx, 0 ≤ planeSide (evalPoint l.1) (evalPoint l.2) x := by
  have hverts : initPentagonCtx.all (fun l =>
      [qPentagon 0, qPentagon 1, qPentagon 2, qPentagon 3, qPentagon 4].all
        (fun v => (qSide l.1 l.2 v).isNonneg)) = true := by decide
  simp only [List.all_eq_true] at hverts
  intro l hl
  refine planeSide_nonneg_on_convexHull (evalPoint l.1) (evalPoint l.2) ?_ x hx
  rintro p ⟨k, rfl⟩
  rw [← evalPoint_qPentagon k]
  have hk_mem : qPentagon k ∈
      [qPentagon 0, qPentagon 1, qPentagon 2, qPentagon 3, qPentagon 4] := by
    fin_cases k <;> simp
  exact planeSide_evalPoint_nonneg (hverts l hl (qPentagon k) hk_mem)

theorem nthOpt_allCells_to_part {atoms : List (List QPoint)} {k : Nat} {cell : List QPoint}
    (hnth : nthOpt (allCells atoms) k = some cell) :
    ∃ (i : Fin 4) (atom : List QPoint),
      atom ∈ atoms ∧ cell = transformAtom i atom := by
  unfold allCells at hnth
  set L0 := atoms.map (transformAtom 0)
  set L1 := atoms.map (transformAtom 1)
  set L2 := atoms.map (transformAtom 2)
  set L3 := atoms.map (transformAtom 3)
  have hmem : cell ∈ (L0 ++ L1 ++ L2 ++ L3) := nthOpt_mem _ k hnth
  simp only [List.mem_append] at hmem
  rcases hmem with ((h0 | h1) | h2) | h3
  · rcases List.mem_map.mp h0 with ⟨a, ha, rfl⟩; exact ⟨0, a, ha, rfl⟩
  · rcases List.mem_map.mp h1 with ⟨a, ha, rfl⟩; exact ⟨1, a, ha, rfl⟩
  · rcases List.mem_map.mp h2 with ⟨a, ha, rfl⟩; exact ⟨2, a, ha, rfl⟩
  · rcases List.mem_map.mp h3 with ⟨a, ha, rfl⟩; exact ⟨3, a, ha, rfl⟩

theorem nthOpt_allCells_index {atoms : List (List QPoint)} (i : Fin 4)
    {r : Nat} {atom : List QPoint} (hr : nthOpt atoms r = some atom) :
    nthOpt (allCells atoms) (i.val * atoms.length + r) = some (transformAtom i atom) := by
  have hr_lt : r < atoms.length := nthOpt_lt_length atoms r hr
  set m := atoms.length
  unfold allCells
  set L0 := atoms.map (transformAtom 0)
  set L1 := atoms.map (transformAtom 1)
  set L2 := atoms.map (transformAtom 2)
  set L3 := atoms.map (transformAtom 3)
  have hlen0 : L0.length = m := List.length_map _
  have hlen1 : L1.length = m := List.length_map _
  have hlen2 : L2.length = m := List.length_map _
  fin_cases i
  · simp only [Fin.zero_eta, Nat.zero_mul, Nat.zero_add]
    rw [List.append_assoc, List.append_assoc, nthOpt_append_left L0 _ r (by omega),
      nthOpt_map, hr, Option.map_some]
  · simp only [Fin.mk_one, Nat.one_mul]
    rw [List.append_assoc, List.append_assoc, nthOpt_append_right L0 _ (m + r) (by omega),
      hlen0, Nat.add_sub_cancel_left, nthOpt_append_left L1 _ r (by omega),
      nthOpt_map, hr, Option.map_some]
  · simp only [Fin.reduceFinMk]
    rw [List.append_assoc (L0 ++ L1) L2 L3,
      nthOpt_append_right (L0 ++ L1) (L2 ++ L3) (2 * m + r) (by simp [hlen0, hlen1]; omega)]
    have hsub : 2 * m + r - (L0 ++ L1).length = r := by simp [hlen0, hlen1]; omega
    rw [hsub, nthOpt_append_left L2 L3 r (by omega), nthOpt_map, hr, Option.map_some]
  · simp only [Fin.reduceFinMk]
    rw [nthOpt_append_right (L0 ++ L1 ++ L2) L3 (3 * m + r)
      (by simp [hlen0, hlen1, hlen2]; omega)]
    have hsub : 3 * m + r - (L0 ++ L1 ++ L2).length = r := by
      simp [hlen0, hlen1, hlen2]; omega
    rw [hsub, nthOpt_map, hr, Option.map_some]

/-- Main Soundness Theorem: for any polygon table `atoms` and BSP certificate `tree`,
`checkFullDissection atoms tree = true` implies `0 < atoms.length`, exact pointwise
coverage `(⋃ i : Fin 4, partOf atoms i) = regularPentagon`, pairwise disjoint topological
interiors of the four parts, pairwise disjoint topological interiors of all individual cells,
and non-degeneracy of all polygons. -/
theorem checkFullDissection_sound {atoms : List (List QPoint)} {tree : BspTree}
    (hvalid : checkFullDissection atoms tree = true) :
    0 < atoms.length ∧
    (∀ poly ∈ prototypePolygonsOf atoms,
      3 ≤ poly.length ∧ IsClosed (closedPolygon poly) ∧ (interior (closedPolygon poly)).Nonempty) ∧
    (⋃ i : Fin 4, partOf atoms i) = regularPentagon ∧
    Pairwise (fun i j : Fin 4 => Disjoint (interior (partOf atoms i)) (interior (partOf atoms j))) ∧
    (∀ (k₁ k₂ : Nat) (c₁ c₂ : List QPoint),
      nthOpt (allCells atoms) k₁ = some c₁ →
      nthOpt (allCells atoms) k₂ = some c₂ →
      k₁ ≠ k₂ →
      Disjoint (interior (closedPolygon (evalPoly c₁)))
               (interior (closedPolygon (evalPoly c₂)))) := by
  unfold checkFullDissection at hvalid
  simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at hvalid
  rcases hvalid with ⟨hlen_pos, hcells_valid, hbsp⟩
  set cells := allCells atoms
  have hpart_sub : ∀ i : Fin 4, partOf atoms i ⊆ regularPentagon := by
    intro i x hx
    unfold partOf prototypePolygonsOf at hx
    simp only [Set.mem_iUnion, List.mem_map] at hx
    rcases hx with ⟨_, ⟨atom, hatom, rfl⟩, hx_poly⟩
    rw [← closedPolygon_transformAtom i atom] at hx_poly
    have hcell_mem : transformAtom i atom ∈ cells := by
      unfold cells allCells
      fin_cases i <;> simp [List.mem_map_of_mem hatom]
    exact (checkCellValid_sound (hcells_valid _ hcell_mem)).2.2 hx_poly
  have hproto_props : ∀ poly ∈ prototypePolygonsOf atoms,
      3 ≤ poly.length ∧ IsClosed (closedPolygon poly) ∧ (interior (closedPolygon poly)).Nonempty := by
    intro poly hpoly
    rcases List.mem_map.mp hpoly with ⟨atom, hatom, rfl⟩
    have hcell_mem : transformAtom 0 atom ∈ cells := by
      unfold cells allCells
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map_of_mem hatom)))
    obtain ⟨hlen3, hint, _⟩ := checkCellValid_sound (hcells_valid _ hcell_mem)
    rw [closedPolygon_transformAtom 0 atom] at hint
    have hmap0 : (evalPoly atom).map (partIsometry 0) = evalPoly atom := by
      change (evalPoly atom).map id = evalPoly atom
      exact List.map_id _
    rw [hmap0] at hint
    have hlen_eq : (evalPoly (transformAtom 0 atom)).length = (evalPoly atom).length := by
      dsimp only [transformAtom, orientCell, evalPoly]
      split_ifs <;> simp
    rw [hlen_eq] at hlen3
    exact ⟨hlen3, isClosed_closedPolygon _, hint⟩
  have hunion_eq : (⋃ i : Fin 4, partOf atoms i) = regularPentagon := by
    apply Set.Subset.antisymm
    · exact Set.iUnion_subset hpart_sub
    · intro x hx
      obtain ⟨⟨k, cell⟩, hp_mem, hx_cell⟩ :=
        checkBsp_coverage tree initPentagonCtx (enumerateFrom 0 cells) x hbsp
          (regularPentagon_satisfies_initCtx hx)
      have hnth : nthOpt cells k = some cell := (mem_enumerateFrom_zero cells k cell).mp hp_mem
      obtain ⟨i, atom, hatom, rfl⟩ := nthOpt_allCells_to_part hnth
      rw [closedPolygon_transformAtom i atom] at hx_cell
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      unfold partOf prototypePolygonsOf
      exact Set.mem_iUnion₂.mpr ⟨evalPoly atom, List.mem_map_of_mem hatom, hx_cell⟩
  -- Prepare the line-avoidance uniqueness argument for disjoint interiors
  let avoidQ : List (QPoint × QPoint) := initPentagonCtx ++ tree.splitLines
  let avoidP : List (Plane × Plane) := avoidQ.map (fun l => (evalPoint l.1, evalPoint l.2))
  have havoid_proper : ∀ l ∈ avoidP, l.1 ≠ l.2 := by
    intro l hl
    rcases List.mem_map.mp hl with ⟨q, hq, rfl⟩
    rcases List.mem_append.mp hq with hinit | hsplit
    · exact initPentagonCtx_proper q hinit
    · exact splitLines_proper hbsp q hsplit
  have unique_cell_of_open :
      ∀ {U : Set Plane}, IsOpen U → U.Nonempty → U ⊆ regularPentagon →
      ∃ (y : Plane) (owner : Nat),
        y ∈ U ∧
        ∀ (j : Nat) (c : List QPoint),
          nthOpt cells j = some c → j ≠ owner → y ∉ closedPolygon (evalPoly c) := by
    intro U hU hne hU_pent
    obtain ⟨y, hyU, hy_avoid⟩ := exists_mem_open_avoiding_lines avoidP havoid_proper hU hne
    have hy_pent : y ∈ regularPentagon := hU_pent hyU
    have hy_init_nn := regularPentagon_satisfies_initCtx hy_pent
    have hy_init_pos : ∀ l ∈ initPentagonCtx, 0 < planeSide (evalPoint l.1) (evalPoint l.2) y := by
      intro l hl
      have hnn := hy_init_nn l hl
      have hne0 : planeSide (evalPoint l.1) (evalPoint l.2) y ≠ 0 :=
        hy_avoid (evalPoint l.1, evalPoint l.2)
          (List.mem_map_of_mem (List.mem_append_left _ hl))
      exact lt_of_le_of_ne hnn hne0.symm
    have hy_split_ne : ∀ l ∈ tree.splitLines, planeSide (evalPoint l.1) (evalPoint l.2) y ≠ 0 := by
      intro l hl
      exact hy_avoid (evalPoint l.1, evalPoint l.2)
        (List.mem_map_of_mem (List.mem_append_right _ hl))
    obtain ⟨owner, howner⟩ :=
      checkBsp_uniqueness tree initPentagonCtx (enumerateFrom 0 cells) y hbsp
        hy_init_pos hy_split_ne
    refine ⟨y, owner, hyU, fun j c hj hne_j => ?_⟩
    exact howner (j, c) ((mem_enumerateFrom_zero cells j c).mpr hj) hne_j
  have hcells_disj :
      ∀ (k₁ k₂ : Nat) (c₁ c₂ : List QPoint),
        nthOpt cells k₁ = some c₁ → nthOpt cells k₂ = some c₂ → k₁ ≠ k₂ →
        Disjoint (interior (closedPolygon (evalPoly c₁)))
                 (interior (closedPolygon (evalPoly c₂))) := by
    intro k₁ k₂ c₁ c₂ hk1 hk2 hne
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne_emp
    have hnonemp : (interior (closedPolygon (evalPoly c₁)) ∩
        interior (closedPolygon (evalPoly c₂))).Nonempty :=
      Set.ne_empty_iff_nonempty.mp hne_emp
    have hopen : IsOpen (interior (closedPolygon (evalPoly c₁)) ∩
        interior (closedPolygon (evalPoly c₂))) :=
      isOpen_interior.inter isOpen_interior
    have hsub : interior (closedPolygon (evalPoly c₁)) ∩
        interior (closedPolygon (evalPoly c₂)) ⊆ regularPentagon := by
      intro z hz
      exact (checkCellValid_sound (hcells_valid c₁ (nthOpt_mem cells k₁ hk1))).2.2
        (interior_subset hz.1)
    obtain ⟨y, owner, ⟨hy1, hy2⟩, hunique⟩ := unique_cell_of_open hopen hnonemp hsub
    by_cases ho1 : k₁ = owner
    · subst ho1
      exact hunique k₂ c₂ hk2 hne.symm (interior_subset hy2)
    · exact hunique k₁ c₁ hk1 ho1 (interior_subset hy1)
  have hparts_disj :
      Pairwise (fun i j : Fin 4 =>
        Disjoint (interior (partOf atoms i)) (interior (partOf atoms j))) := by
    intro i j hij
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne_emp
    have hnonemp : (interior (partOf atoms i) ∩ interior (partOf atoms j)).Nonempty :=
      Set.ne_empty_iff_nonempty.mp hne_emp
    have hopen : IsOpen (interior (partOf atoms i) ∩ interior (partOf atoms j)) :=
      isOpen_interior.inter isOpen_interior
    have hsub : interior (partOf atoms i) ∩ interior (partOf atoms j) ⊆ regularPentagon :=
      fun z hz => hpart_sub i (interior_subset hz.1)
    obtain ⟨y, owner, ⟨hyi, hyj⟩, hunique⟩ := unique_cell_of_open hopen hnonemp hsub
    have hyi' : y ∈ partOf atoms i := interior_subset hyi
    have hyj' : y ∈ partOf atoms j := interior_subset hyj
    unfold partOf prototypePolygonsOf at hyi' hyj'
    simp only [Set.mem_iUnion, List.mem_map] at hyi' hyj'
    rcases hyi' with ⟨_, ⟨atom_i, hatom_i, rfl⟩, hy_ci⟩
    rcases hyj' with ⟨_, ⟨atom_j, hatom_j, rfl⟩, hy_cj⟩
    obtain ⟨ri, hri⟩ := (mem_iff_exists_nthOpt atoms atom_i).mp hatom_i
    obtain ⟨rj, hrj⟩ := (mem_iff_exists_nthOpt atoms atom_j).mp hatom_j
    have hri_lt : ri < atoms.length := nthOpt_lt_length atoms ri hri
    have hrj_lt : rj < atoms.length := nthOpt_lt_length atoms rj hrj
    have hnth_i := nthOpt_allCells_index i hri
    have hnth_j := nthOpt_allCells_index j hrj
    rw [← closedPolygon_transformAtom i atom_i] at hy_ci
    rw [← closedPolygon_transformAtom j atom_j] at hy_cj
    have hidx_ne : i.val * atoms.length + ri ≠ j.val * atoms.length + rj := by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
    by_cases ho : i.val * atoms.length + ri = owner
    · rw [← ho] at hunique
      exact hunique (j.val * atoms.length + rj) (transformAtom j atom_j) hnth_j hidx_ne.symm hy_cj
    · exact hunique (i.val * atoms.length + ri) (transformAtom i atom_i) hnth_i ho hy_ci
  exact ⟨hlen_pos, hproto_props, hunion_eq, hparts_disj, hcells_disj⟩

end Pentagon
