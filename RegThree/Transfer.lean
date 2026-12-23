import RegThree.Layout
import RegThree.Partner

noncomputable section
/-! Conjugate the literal problem to the complex plane. -/
namespace RegThree
open Set Complex

open scoped ComplexConjugate

namespace Layout
variable {n : ℕ} (L : Layout n)

theorem separate (hn : 5 ≤ n) (h3 : ¬3 ∣ n) : L.Separate := by
  intro i j z _ hc hi hj
  by_contra hij
  have h0 : L.rel i j 0 = 0 := by
    change L.f j (L.center i) = 0
    rw [hc,center,IsometryEquiv.apply_symm_apply]
  obtain ⟨x,b,h⟩ := iso_form (L.rel i j)
  simp only [h0,zero_add] at h
  have hh := h (L.f i z)
  rw [rel,IsometryEquiv.trans_apply,IsometryEquiv.symm_apply_apply] at hh
  have e : (if b then conj (L.f i z) else L.f i z)^n = 1 := by
    have h' : L.f i z ^ n = 1 := Eq.trans hi (one_pow _)
    split <;> simp [← map_pow,h']
  have hx : x^n = 1 := by
    have h' : L.f j z ^ n = 1 := Eq.trans hj (one_pow _)
    rw [hh,mul_pow,e,mul_one] at h'
    exact Circle.ext (by rw [Circle.coe_pow,Circle.coe_one]; exact h')
  have eq : L.part j = turn x (reflect b (L.part i)) := by
    rw [← L.rel_part i j]
    cases b <;> simp only [turn,reflect,flip,image_image,Bool.false_eq_true,ite_true,ite_false] <;>
      exact congrArg (fun f => f '' L.part i) (funext h)
  obtain ⟨k,_,_,ht⟩ := L.tiles hij
  rw [eq] at ht
  exact no_partner hn h3 L.full hx ht _ (L.rel_part k i)
end Layout

private theorem plane_ext {u v : Plane} (h : u 0 = v 0) (h' : u 1 = v 1) : u = v := by
  ext i; fin_cases i
  · exact h
  · exact h'

/-- The same coordinates as in the four-piece problem, without importing it. -/
def coords : Plane ≃ᵢ ℂ where
  toFun p := ⟨p 0,p 1⟩
  invFun z := !₂[z.re,z.im]
  left_inv _ := plane_ext rfl rfl
  right_inv _ := Complex.ext rfl rfl
  isometry_toFun := by
    apply Isometry.of_dist_eq
    intro p q
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    rw [dist_eq_norm,dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,← normSq_eq_norm_sq,normSq_apply]
    simp only [sub_re,sub_im,PiLp.sub_apply]
    ring

variable {n : ℕ} {P : Set Plane}

theorem coords_vertex (i : Fin n) : coords (vertex n i) = root n ^ i.val := by
  rw [root_pow,cis,step,show (i.val:ℝ)*(2*Real.pi/n) = 2*Real.pi*i.val/n by ring]
  apply Complex.ext
  · rw [exp_ofReal_mul_I_re]; rfl
  · rw [exp_ofReal_mul_I_im]; rfl

theorem coords_polygon (hn : 0 < n) : coords '' polygon n = frame n 1 := by
  let : NeZero n := ⟨hn.ne'⟩
  rw [polygon,iso_hull,frame]; congr 1
  ext z
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    rw [coords_vertex]; exact (root_pow_n hn i.val).trans (one_pow _).symm
  · intro hz
    obtain ⟨k,hk,he⟩ := (root_primitive hn).eq_pow_of_pow_eq_one (show z^n = 1 from Eq.trans hz (one_pow _))
    exact ⟨_,⟨⟨k,hk⟩,rfl⟩,(coords_vertex _).trans he⟩

theorem Polygonal.transfer (h : Polygonal P) :
    Region (coords '' P) ∧ (interior (coords '' P)).Nonempty := by
  obtain ⟨L,hL,hp,rfl⟩ := h
  let C := fun l : List Plane => convexHull ℝ {p | p ∈ l}
  have cell (l) (hl : l ∈ L) : Cell (coords '' C l) := by
    refine ⟨⟨_,(List.finite_toSet l).image coords,iso_hull coords _⟩,?_⟩
    rw [← iso_int]; exact (hp l hl).2.2.image _
  constructor
  · refine ⟨_,(List.finite_toSet L).image (fun l => coords '' C l),?_,?_⟩
    · rintro _ ⟨l,hl,rfl⟩; exact cell l hl
    · rw [sUnion_image]; simp only [image_iUnion]; rfl
  · obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil L hL
    exact (cell l hl).thick.mono (interior_mono (image_mono (subset_iUnion₂_of_subset l hl (Subset.refl _))))

theorem Three.layout (h : Three n) (hn : 0 < n) : Nonempty (Layout n) := by
  obtain ⟨P,f,hp,he,hd⟩ := h
  let g := fun i => (coords.symm.trans (f i)).trans coords
  have hg (i) : g i '' (coords '' P) = coords '' (f i '' P) := by simp [g,image_image]
  exact ⟨⟨_,g,hp.transfer.1,hp.transfer.2,by simp_rw [hg]; rw [← image_iUnion,he,coords_polygon hn],
    fun i j hi => by dsimp only; rw [hg,hg,← iso_int coords,← iso_int coords,disjoint_image_iff coords.injective]; exact hd hi⟩⟩
end RegThree
