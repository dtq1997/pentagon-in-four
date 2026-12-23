module

public import OddFour.Generic

@[expose] public section

/-! §8. A conditional criterion for the prescribed motions, in the unscaled
polygon. The construction of a polygonal prototype satisfying the count is
not part of this criterion. -/
noncomputable section
open Set Pentagon
open scoped Classical
namespace OddFour

private theorem vertex_mirror {n : ℕ} (i : Fin n) (hi : i.val ≠ 0) :
    vertex n ⟨n - i.val, by omega⟩ = reflectIsometry (vertex n i) := by
  let j : Fin n := ⟨n - i.val, by omega⟩
  have ha : 2 * Real.pi * (j.val : ℝ) / n =
      2 * Real.pi - 2 * Real.pi * (i.val : ℝ) / n := by
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    dsimp only [j]
    rw [Nat.cast_sub i.isLt.le]
    field_simp
  change vertex n j = _
  apply Pentagon.Plane.ext <;> simp [vertex, ha, Real.cos_two_pi_sub, Real.sin_two_pi_sub]

private theorem reflect_vertex_mem {n : ℕ} (i : Fin n) :
    reflectIsometry (vertex n i) ∈ range (vertex n) := by
  by_cases hi : i.val = 0
  · exact ⟨i, by apply Pentagon.Plane.ext <;> simp [vertex, hi]⟩
  exact ⟨_,vertex_mirror i hi⟩

/-- The vertex on the positive axis and its two neighbours span a triangle
of positive signed area, including when `n = 3`. -/
theorem neighbor_orientation {n : ℕ} (hn : 3 ≤ n) :
    0 < planeSide (vertex n ⟨0, by omega⟩) (vertex n ⟨1, by omega⟩) (vertex n ⟨n-1, by omega⟩) := by
  rw [vertex_mirror (n := n) ⟨1, by omega⟩ (by simp)]
  have hn₂ : (2 : ℝ) < n := by exact_mod_cast (show 2 < n from hn)
  have hn₀ : (0 : ℝ) < n := by linarith
  have h₀ : 0 < 2 * Real.pi / n := by positivity
  have hπ : 2 * Real.pi / n < Real.pi := by
    rw [div_lt_iff₀ hn₀, mul_comm]
    exact mul_lt_mul_of_pos_left hn₂ Real.pi_pos
  have hs := Real.sin_pos_of_pos_of_lt_pi h₀ hπ
  have hc : Real.cos (2 * Real.pi / n) < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ.le h₀
  simp [planeSide, planeDet, vertex]
  linarith [mul_pos (sub_pos.mpr hc) hs]

theorem polygon_interior_nonempty {n : ℕ} (hn : 3 ≤ n) :
    (interior (polygon n)).Nonempty := by
  exact nonempty_interior_of_triangle (mem_range_self _) (mem_range_self _) (mem_range_self _)
    (neighbor_orientation hn)

theorem polygon_closure_interior {n : ℕ} (hn : 3 ≤ n) :
    closure (interior (polygon n)) = polygon n :=
  ((convex_convexHull ℝ (range (vertex n))).closure_interior_eq_closure_of_nonempty_interior
    (polygon_interior_nonempty hn)).trans (polygon_closed n).closure_eq

theorem reflect_mem_polygon_iff {n : ℕ} {x : Plane} :
    reflectIsometry x ∈ polygon n ↔ x ∈ polygon n := by
  have h : polygon n ⊆ reflectIsometry ⁻¹' polygon n := by
    refine convexHull_min ?_ ((convex_convexHull ℝ (range (vertex n))).linear_preimage
      reflectLinear.toLinearEquiv.toLinearMap)
    rintro _ ⟨i, rfl⟩
    exact subset_convexHull ℝ _ (reflect_vertex_mem i)
  exact ⟨fun hx => reflectIsometry_involutive x ▸ h hx, fun hx => h hx⟩

def motionGroup (n M : ℕ) : Subgroup (Plane ≃ᵢ Plane) :=
  Subgroup.closure {turn n M, reflectIsometry}

instance motionGroup_countable (n M : ℕ) : Countable (motionGroup n M) :=
  countable_generated ((Set.countable_singleton reflectIsometry).insert (turn n M))

/-- The possible sources of `x`, in the order of `motions n M`. -/
def preimages (n M : ℕ) (x : Plane) : Fin 4 → Plane :=
  ![x, (turn n M)⁻¹ x, reflectIsometry x, (turn n M)⁻¹ (reflectIsometry x)]

theorem preimages_eq_inv (n M : ℕ) (x : Plane) (i : Fin 4) :
    preimages n M x i = (motions n M i)⁻¹ x := by
  fin_cases i <;> rfl

/-- Count indices, not distinct source points. -/
def preimageCount (n M : ℕ) (P : Set Plane) (x : Plane) : ℕ :=
  (Finset.univ.filter fun i => preimages n M x i ∈ P).card

theorem preimageCount_reflect (n M : ℕ) (P : Set Plane) (x : Plane) :
    preimageCount n M P (reflectIsometry x) = preimageCount n M P x := by
  unfold preimageCount
  refine Finset.card_equiv ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap 1 3)) ?_
  intro i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  fin_cases i <;> simp [preimages, Equiv.swap_apply_def, reflectIsometry_involutive]

variable {n M : ℕ} {P : Set Plane}

/-- Generic points cannot lie on the reflection axis. The two possible
representatives have the same count and the same target membership. -/
theorem preimageCount_of_upper {ι : Type*} {L : ι → Plane × Plane}
    (h : ∀ x, Generic (motionGroup n M) L x → 0 < x 1 →
      preimageCount n M P x = (polygon n).indicator (fun _ => 1) x) :
    ∀ x, Generic (motionGroup n M) L x →
      preimageCount n M P x = (polygon n).indicator (fun _ => 1) x := by
  intro x hx
  have hS : reflectIsometry ∈ motionGroup n M := Subgroup.subset_closure (by simp)
  have hne : reflectIsometry ≠ 1 := by
    intro e
    have he := congrArg (fun f : Plane ≃ᵢ Plane => f !₂[0, 1] 1) e
    norm_num at he
  have hy : x 1 ≠ 0 := by
    intro e
    apply (hx _ hS).1 hne
    exact Pentagon.Plane.ext (by simp) (by simp [e])
  rcases lt_or_gt_of_ne hy with hn | hp
  · have h' := h (reflectIsometry x) (hx.map hS) (by simpa using hn)
    simpa only [preimageCount_reflect, Set.indicator, reflect_mem_polygon_iff] using h'
  · exact h x hx hp

variable {ι : Type*} [Countable ι] {L : ι → Plane × Plane}

/-- For a finite family of genuine boundary lines, one hit inside and zero
outside on generic orbits suffice. No restriction on `M` or parity is needed. -/
theorem dissects_of_generic_count (hn : 3 ≤ n) (hp : Polygonal P)
    (hL : ∀ i, (L i).1 ≠ (L i).2)
    (hcount : ∀ x, Generic (motionGroup n M) L x →
      preimageCount n M P x = (polygon n).indicator (fun _ => 1) x) :
    Dissects (polygon n) P (motions n M) := by
  have checks (x : Plane) (hx : Generic (motionGroup n M) L x) :
      (x ∈ polygon n ↔ ∃ i, x ∈ motions n M i '' P) ∧
      ∀ i j, x ∈ motions n M i '' P → x ∈ motions n M j '' P → i = j := by
    let s := Finset.univ.filter fun i => preimages n M x i ∈ P
    have hi (i : Fin 4) : i ∈ s ↔ x ∈ motions n M i '' P := by
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, preimages_eq_inv]
      exact (Set.ext_iff.mp ((motions n M i).toEquiv.image_eq_preimage_symm P) x).symm
    have hc : s.card = (polygon n).indicator (fun _ => 1) x := hcount x hx
    have hpos : x ∈ polygon n ↔ 0 < s.card := by
      rw [hc, Set.indicator]
      split <;> simp [*]
    have hle : s.card ≤ 1 := by rw [hc, Set.indicator]; split <;> simp
    exact ⟨hpos.trans (Finset.card_pos.trans (exists_congr hi)),
      fun i j h₁ h₂ => Finset.card_le_one_iff.mp hle ((hi i).mpr h₁) ((hi j).mpr h₂)⟩
  exact dissects_of_generic hp (polygon_closed n) (polygon_closure_interior hn) hL
    (fun x hx => (checks x hx).1) (fun x hx => (checks x hx).2)

theorem dissects_of_upper_count (hn : 3 ≤ n) (hp : Polygonal P)
    (hL : ∀ i, (L i).1 ≠ (L i).2)
    (hcount : ∀ x, Generic (motionGroup n M) L x → 0 < x 1 →
      preimageCount n M P x = (polygon n).indicator (fun _ => 1) x) :
    Dissects (polygon n) P (motions n M) :=
  dissects_of_generic_count hn hp hL (preimageCount_of_upper hcount)

end OddFour
