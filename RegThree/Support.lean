module

public import RegThree.Face
public import RegThree.Endpoint

@[expose] public section

noncomputable section
/-! Finiteness in both the angular and spatial variables. -/
namespace RegThree
open Set Complex Function AddMonoidAlgebra

variable {C P V : Set ℂ} {d z : ℂ} {K : Set (Set ℂ)}

theorem height_axis {x y : ℂ} (hd : d ≠ 0) (hne : x ≠ y) (he : height d x = height d y) :
    axis (x-y) = axis d := by
  rw [← div_eq_one_iff_eq (axis_ne hd),← axis_div,axis_real (div_ne_zero (sub_ne_zero.mpr hne) hd)]
  change height d (x-y) = 0
  rw [map_sub,he,sub_self]

theorem cell_axes (hc : Cell C) : {a | ∃ z d, d ≠ 0 ∧ Face C z d ∧ axis d = a}.Finite := by
  obtain ⟨V,hv,rfl⟩ := hc.finite
  refine ((hv.prod hv).image (fun p => axis (p.1-p.2))).subset ?_
  rintro _ ⟨z,d,hd,h,rfl⟩
  obtain ⟨x,hx,y,hy,hne,hx',hy'⟩ := h.vertices
  exact ⟨(x,y),⟨hx,hy⟩,height_axis hd hne (hx'.trans hy'.symm)⟩

theorem tip_face (hf : K.Finite) (hk : ∀ C ∈ K, Cell C) (hd : d ≠ 0)
    (ht : tip (⋃₀ K) z d ≠ 0) : ∃ C ∈ K, Face C z d ∨ Face C z (-d) := by
  by_cases hj : jump (⋃₀ K) z d = 0
  · have hh : jump (⋃₀ K) z (-d) ≠ 0 := fun h => ht (by simp [tip,hj,h])
    simpa only [neg_neg,or_comm] using jump_face hf hk (neg_ne_zero.mpr hd) hh
  exact jump_face hf hk hd hj

theorem Region.axes (hp : Region P) : {a | ∃ z d, d ≠ 0 ∧ tip P z d ≠ 0 ∧ axis d = a}.Finite := by
  obtain ⟨K,hf,hk,rfl⟩ := hp
  apply (hf.biUnion (fun C h => cell_axes (hk C h))).subset
  rintro _ ⟨z,d,hd,ht,rfl⟩
  obtain ⟨C,hc,h|h⟩ := tip_face hf hk hd ht
  · exact mem_iUnion₂.mpr ⟨C,hc,z,d,hd,h,rfl⟩
  · exact mem_iUnion₂.mpr ⟨C,hc,z,-d,neg_ne_zero.mpr hd,h,axis_neg _⟩

private theorem tip_vanish (hf : K.Finite) (hk : ∀ C ∈ K, Cell C) (hd : d ≠ 0)
    (hs : ∀ C ∈ K, Ray C z d ↔ Ray C z (-d)) : tip (⋃₀ K) z d = 0 := by
  have same (e) (he : (e/d).im ≠ 0) : Touch (⋃₀ K) z d e ↔ Touch (⋃₀ K) z (-d) e := by
    rw [touch_sUnion hf,touch_sUnion hf]
    apply exists_congr; intro C; by_cases hc : C ∈ K; swap; · simp [hc]
    rw [touch_iff (hk C hc).body he,touch_iff (hk C hc).body (by simpa [div_neg] using he),hs C hc]
    simp only [Side,div_neg,neg_im,neg_mul_neg]
  rw [tip,jump,jump,neg_mul,neg_neg,same _ (left_ne hd),same _ (right_ne hd)]
  abel

private theorem face_levels (C : Set ℂ) (d : ℂ) :
    (height d '' {z | Face C z d ∨ Face C z (-d)}).Finite := by
  rw [ofPred_or,image_union]
  apply Finite.union <;> apply Subsingleton.finite <;> rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  · exact le_antisymm (hx.low _ hy.mem) (hy.low _ hx.mem)
  · simpa using le_antisymm (hx.low _ hy.mem) (hy.low _ hx.mem)

private theorem one_end (C : Set ℂ) (hd : d ≠ 0) (b : ℝ) :
    {z | height d z = b ∧ z ∈ C ∧ ¬ Ray C z d}.Subsingleton := by
  rintro x ⟨hx,hxc,hxr⟩ y ⟨hy,hyc,hyr⟩
  obtain ⟨a,rfl⟩ := (height_eq hd).mp (hy.trans hx.symm)
  rcases lt_trichotomy a 0 with ha|ha|ha
  · exact (hyr ⟨hyc,-a,neg_pos.mpr ha,by simpa using hxc⟩).elim
  · simp [ha]
  · exact (hxr ⟨hxc,a,ha,hyc⟩).elim

theorem Region.finite_tip (hp : Region P) (hd : d ≠ 0) : HasFiniteSupport (fun z => tip P z d) := by
  obtain ⟨K,hf,hk,rfl⟩ := hp
  apply Finite.of_finite_fibers (height d)
  · apply (hf.biUnion (fun C _ => face_levels C d)).subset
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨C,hc,h⟩ := tip_face hf hk hd hz
    exact mem_iUnion₂.mpr ⟨C,hc,z,h,rfl⟩
  intro b _
  apply (hf.biUnion (fun C _ => (one_end C hd b).finite.union
    (one_end C (neg_ne_zero.mpr hd) (-b)).finite)).subset
  rintro z ⟨ht,hz⟩
  change height d z = b at hz
  by_contra hn
  apply ht
  apply tip_vanish hf hk hd
  intro C hc
  constructor
  · intro h; by_contra h'
    exact hn (mem_iUnion₂.mpr ⟨C,hc,.inr ⟨by simp [hz],h.1,h'⟩⟩)
  · intro h; by_contra h'
    exact hn (mem_iUnion₂.mpr ⟨C,hc,.inl ⟨hz,h.1,h'⟩⟩)

open Classical in
def tips (P : Set ℂ) (d : ℂ) : Mass :=
  if h : HasFiniteSupport (fun z => tip P z d) then ofCoeff (Finsupp.ofSupportFinite _ h) else 0

theorem Region.coeff (hp : Region P) (hd : d ≠ 0) (z : ℂ) : (tips P d).coeff z = tip P z d := by
  rw [tips,dite_eq_left (hp.finite_tip hd)]; rfl
end RegThree
