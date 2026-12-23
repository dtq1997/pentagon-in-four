import OddFour.Closure
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-! §§1 and 8. Free orbits avoiding all translates of the boundary lines. -/
open Set Filter TopologicalSpace
namespace OddFour

theorem fixedPoints_closed (g : Plane ≃ᵢ Plane) : IsClosed {x | g x = x} :=
  isClosed_eq g.continuous continuous_id

open scoped RealInnerProductSpace Topology in
/-- Distances to any open ball determine a point. Move a test point a little
in the direction of the putative displacement and subtract squared distances. -/
theorem fixedPoints_interior_eq_empty {g : Plane ≃ᵢ Plane} (hg : g ≠ 1) :
    interior {x | g x = x} = ∅ := by
  apply Set.not_nonempty_iff_eq_empty.mp
  rintro ⟨y,hy⟩
  apply hg
  ext x : 1
  let v := g x - x
  have hc : Continuous (fun t : ℝ => y + t • v) := by fun_prop
  have near : ∀ᶠ t : ℝ in 𝓝 0, y + t • v ∈ {z | g z = z} :=
    hc.continuousAt (show {z | g z = z} ∈ 𝓝 (y + (0:ℝ) • v) by
      simpa using mem_interior_iff_mem_nhds.mp hy)
  obtain ⟨t,ht,he⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (near.filter_mono nhdsWithin_le_nhds)).exists
  have eq (w : Plane) (hw : g w = w) : 2 * ⟪w, v⟫ = ‖g x‖ ^ 2 - ‖x‖ ^ 2 := by
    have h := congrArg (· ^ 2) (g.dist_eq w x)
    rw [hw,dist_eq_norm,dist_eq_norm,norm_sub_sq_real,norm_sub_sq_real] at h
    rw [show v = g x - x from rfl,inner_sub_right]
    linear_combination -h
  have h := (eq _ he).trans (eq _ (interior_subset hy)).symm
  rw [inner_add_left,real_inner_smul_left] at h
  exact sub_eq_zero.mp (inner_self_eq_zero.mp ((mul_eq_zero.mp
    (add_eq_left.mp (mul_left_cancel₀ two_ne_zero h))).resolve_left ht.ne'))

variable {ι : Type*}

/-- No nonidentity element fixes `x`, and no point of its orbit lies on a
boundary line. A pair of distinct endpoints specifies each full affine line. -/
def Generic (Γ : Subgroup (Plane ≃ᵢ Plane)) (L : ι → Plane × Plane) (x : Plane) : Prop :=
  ∀ g ∈ Γ, (g ≠ 1 → g x ≠ x) ∧ ∀ i, Pentagon.planeSide (L i).1 (L i).2 (g x) ≠ 0

variable {Γ : Subgroup (Plane ≃ᵢ Plane)} {L : ι → Plane × Plane} {x : Plane}

theorem Generic.eq_of_apply_eq (hx : Generic Γ L x) {g h : Plane ≃ᵢ Plane}
    (hg : g ∈ Γ) (hh : h ∈ Γ) (he : g x = h x) : g = h := by
  by_contra hne
  apply (hx _ (Γ.mul_mem (Γ.inv_mem hg) hh)).1 (mt inv_mul_eq_one.mp hne)
  rw [IsometryEquiv.mul_apply, ← he, IsometryEquiv.inv_apply_self]

theorem Generic.map (hx : Generic Γ L x) {g : Plane ≃ᵢ Plane} (hg : g ∈ Γ) :
    Generic Γ L (g x) := by
  intro h hh
  refine ⟨?_, (hx _ (Γ.mul_mem hh hg)).2⟩
  exact fun hne he => hne (mul_eq_right.mp (hx.eq_of_apply_eq (Γ.mul_mem hh hg) hg he))

theorem Generic.notMem_image (hx : Generic Γ L x) {g : Plane ≃ᵢ Plane} (hg : g ∈ Γ) (i : ι) :
    x ∉ g '' {y | Pentagon.planeSide (L i).1 (L i).2 y = 0} := by
  rintro ⟨y, hy, rfl⟩
  have h := (hx _ (Γ.inv_mem hg)).2 i
  rw [IsometryEquiv.inv_apply_self] at h
  exact h hy

/-- In particular, the two generators of §1 suffice: all elements are finite
words in the generators and their inverses. -/
theorem countable_generated {s : Set (Plane ≃ᵢ Plane)} (hs : s.Countable) :
    Countable (Subgroup.closure s) := by
  change ((Subgroup.closure s).toSubmonoid : Set (Plane ≃ᵢ Plane)).Countable
  rw [Subgroup.closure_toSubmonoid, ← Set.image_inv_eq_inv, Submonoid.closure_eq_image_prod,
    ← Set.range_list_map_coe]
  have := (hs.union (hs.image (·⁻¹))).to_subtype
  exact (Set.countable_range _).image _

/-- Baire's theorem applies simultaneously to all group elements and lines. -/
theorem dense_generic (Γ : Subgroup (Plane ≃ᵢ Plane)) [Countable Γ] [Countable ι]
    (hL : ∀ i, (L i).1 ≠ (L i).2) : Dense {x | Generic Γ L x} := by
  have hΓ : (Γ : Set (Plane ≃ᵢ Plane)).Countable := Set.to_countable _
  apply dense_of_mem_residual
  change ∀ᶠ x in residual Plane, Generic Γ L x
  unfold Generic
  refine (eventually_countable_ball hΓ).mpr fun g _ => eventually_and.mpr ⟨?_, ?_⟩
  · refine eventually_countable_forall.mpr fun hg => ?_
    exact residual_of_dense_open (fixedPoints_closed g).isOpen_compl
      (interior_eq_empty_iff_dense_compl.mp (fixedPoints_interior_eq_empty hg))
  · refine eventually_countable_forall.mpr fun i => ?_
    have hd : Dense {y | Pentagon.planeSide (L i).1 (L i).2 y ≠ 0} :=
      dense_iff_inter_open.mpr fun _ ho hn =>
        (Pentagon.open_inter_compl_line_nonempty ho hn (hL i)).2
    have ho := isOpen_ne_fun (Pentagon.continuous_planeSide (L i).1 (L i).2)
      (continuous_const (y := (0 : ℝ)))
    exact residual_of_dense_open (ho.preimage g.continuous)
      (hd.preimage g.toHomeomorph.isOpenMap)

/-- The two matching checks are needed only on the generic orbits. -/
theorem dissects_of_generic [Countable Γ] [Countable ι]
    {T P : Set Plane} {f : Fin 4 → (Plane ≃ᵢ Plane)}
    (hp : Polygonal P) (ht : IsClosed T) (ht' : closure (interior T) = T)
    (hL : ∀ i, (L i).1 ≠ (L i).2)
    (hmem : ∀ x, Generic Γ L x → (x ∈ T ↔ ∃ i, x ∈ f i '' P))
    (huniq : ∀ x, Generic Γ L x → ∀ i j, x ∈ f i '' P → x ∈ f j '' P → i = j) :
    Dissects T P f :=
  dissects_of_dense hp ht ht' (dense_generic Γ hL) hmem huniq

end OddFour
