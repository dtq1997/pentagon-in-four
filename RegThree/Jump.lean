module

public import Mathlib.Tactic.FieldSimp
public import RegThree.Basic

@[expose] public section

noncomputable section
/-! Approach a ray from a specified side. The transverse limit is taken first. -/
namespace RegThree
open Set Filter Topology Complex

def probe (z d e : ℂ) : Filter ℂ :=
  (𝓝[>] (0:ℝ)).bind fun a => Filter.map (fun b : ℝ => z + a • d + b • e) (𝓝[>] 0)

def Ray (C : Set ℂ) (z d : ℂ) : Prop := z ∈ C ∧ ∃ a : ℝ, 0 < a ∧ z + a • d ∈ C

def Side (C : Set ℂ) (z d e : ℂ) : Prop := ∃ w ∈ C, 0 < ((w-z)/d).im * (e/d).im

def Touch (C : Set ℂ) (z d e : ℂ) : Prop := ∃ᶠ x in probe z d e, x ∈ C

structure Body (C : Set ℂ) : Prop where
  convex : Convex ℝ C
  closed : IsClosed C
  thick : (interior C).Nonempty

variable {C : Set ℂ} {z d e : ℂ}

instance (z d e : ℂ) : NeBot (probe z d e) := by
  rw [neBot_iff]
  intro h
  have hf : ∀ᶠ _ in probe z d e, False := h.symm ▸ (show ∀ᶠ _ : ℂ in ⊥, False by simp)
  simp only [probe,eventually_bind,eventually_map] at hf
  exact hf.exists.choose_spec.exists.choose_spec

theorem tend_line (z d : ℂ) : Tendsto (fun a : ℝ => z + a • d) (𝓝[>] 0) (𝓝 z) := by
  have h : Continuous (fun a : ℝ => z + a • d) := by fun_prop
  simpa only [zero_smul,add_zero] using h.continuousAt (x := 0) |>.tendsto |>.mono_left (nhdsWithin_le_nhds (s := Ioi 0))

theorem Touch.ray (h : Touch C z d e) (hc : IsClosed C) : Ray C z d := by
  have ha := frequently_bind.mp h
  have he : ∃ᶠ a : ℝ in 𝓝[>] 0, z + a • d ∈ C := ha.mono fun _ h' =>
    hc.mem_of_frequently_of_tendsto (frequently_map.mp h') (tend_line _ e)
  exact ⟨hc.mem_of_frequently_of_tendsto he (tend_line _ _),
    (eventually_mem_nhdsWithin.and_frequently he).exists⟩

theorem Touch.side (h : Touch C z d e) (hne : (e/d).im ≠ 0) : Side C z d e := by
  have hd : d ≠ 0 := by intro he; simp [he] at hne
  obtain ⟨a,ha⟩ := (frequently_bind.mp h).exists
  obtain ⟨b,hb,hmem⟩ := (eventually_mem_nhdsWithin.and_frequently (frequently_map.mp ha)).exists
  refine ⟨_,hmem,?_⟩
  rw [show z + a • d + b • e - z = a • d + b • e by abel,real_smul,real_smul,add_div,
    mul_div_cancel_right₀ _ hd,mul_div_assoc,add_im,ofReal_im,zero_add,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,mul_assoc]
  exact mul_pos hb (mul_self_pos.mpr hne)

theorem Ray.segment (h : Ray C z d) (hc : Convex ℝ C) :
    ∃ l : ℝ, 0 < l ∧ ∀ a ∈ Icc (0:ℝ) l, z + a • d ∈ C := by
  obtain ⟨hz,l,hl,hz'⟩ := h
  refine ⟨l,hl,fun a ha => ?_⟩
  have hh := hc.add_smul_sub_mem hz hz' (t := a/l)
    ⟨div_nonneg ha.1 hl.le,(div_le_one hl).mpr ha.2⟩
  rwa [add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ hl.ne'] at hh

private theorem Side.coords (h : Side C z d e) (hc : Body C) :
    ∃ x y : ℝ, 0 < y ∧ z + x • d + y • e ∈ interior C := by
  obtain ⟨w,hw,hs⟩ := h
  have hd : d ≠ 0 := by intro he; simp [he] at hs
  have hm : w ∈ closure (interior C) := by
    rw [hc.convex.closure_interior_eq_closure_of_nonempty_interior hc.thick]; exact subset_closure hw
  have ho : IsOpen {v : ℂ | 0 < ((v-z)/d).im * (e/d).im} := isOpen_lt continuous_const (by fun_prop)
  obtain ⟨v,hv,hvi⟩ := ((ho.eventually_mem hs).and_frequently (mem_closure_iff_frequently.mp hm)).exists
  let y := ((v-z)/d).im / (e/d).im
  have hy : 0 < y := div_pos_iff.mpr (mul_pos_iff.mp hv)
  have hne := right_ne_zero_of_mul (ne_of_gt (show 0 < ((v-z)/d).im * (e/d).im from hv))
  let w' := (v-z-y • e)/d
  have hw' : w'.im = 0 := by
    unfold w'; rw [sub_div,real_smul,mul_div_assoc,sub_im,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hne).symm
  have hx : w'.re • d = v-z-y • e := by
    rw [real_smul,conj_eq_iff_re.mp (conj_eq_iff_im.mpr hw')]; exact div_mul_cancel₀ _ hd
  exact ⟨w'.re,y,hy,by rw [hx,show z + (v-z-y • e) + y • e = v by abel]; exact hvi⟩

theorem sector_inside (hc : Body C) (hr : Ray C z d) (hs : Side C z d e) :
    ∀ᶠ w in probe z d e, w ∈ interior C := by
  obtain ⟨x,y,hy,hi⟩ := hs.coords hc
  obtain ⟨l,hl,hh⟩ := hr.segment hc.convex
  apply eventually_bind.mpr
  have h0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [eventually_mem_nhdsWithin,h0.eventually_lt_const hl] with a ha hal
  change 0 < a at ha
  let u := fun b : ℝ => (a - b/y*x)/(1-b/y)
  have ht : Tendsto u (𝓝[>] 0) (𝓝 a) := by
    have hu : ContinuousAt u 0 := by unfold u; fun_prop (disch := simp [hy.ne'])
    simpa [u] using hu.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply eventually_map.mpr
  filter_upwards [eventually_mem_nhdsWithin,ht.eventually_const_lt ha,ht.eventually_lt_const hal,
    h0.eventually_lt_const hy]
    with b hb hb' hb'' hby
  have hu : 0 < 1-b/y := sub_pos.mpr ((div_lt_one hy).mpr hby)
  have hmem := hc.convex.combo_self_interior_mem_interior (hh (u b) ⟨hb'.le,hb''.le⟩) hi
    hu.le (div_pos hb hy) (sub_add_cancel _ _)
  have hbu : (1-b/y)*u b = a - b/y*x := mul_div_cancel₀ _ hu.ne'
  simp only [smul_add,smul_smul,hbu,div_mul_cancel₀ _ hy.ne',sub_smul,one_smul] at hmem
  convert hmem using 1; abel

theorem touch_iff (hc : Body C) (hne : (e/d).im ≠ 0) :
    Touch C z d e ↔ Ray C z d ∧ Side C z d e :=
  ⟨fun h => ⟨h.ray hc.closed,h.side hne⟩,fun h =>
    ((sector_inside hc h.1 h.2).mono fun _ hw => interior_subset hw).frequently⟩
end RegThree

/-! Additivity of oriented ray jumps, including internal seams and overlaps within a piece. -/
namespace RegThree
open Set Complex Filter

structure Cell (C : Set ℂ) : Prop where
  finite : ∃ V : Set ℂ, V.Finite ∧ C = convexHull ℝ V
  thick : (interior C).Nonempty

theorem Cell.body {C : Set ℂ} (h : Cell C) : Body C := by
  obtain ⟨⟨V,hV,rfl⟩,hi⟩ := h
  exact ⟨convex_convexHull ..,hV.isClosed_convexHull _,hi⟩

def Region (P : Set ℂ) : Prop := ∃ K : Set (Set ℂ), K.Finite ∧ (∀ C ∈ K, Cell C) ∧ P = ⋃₀ K

variable {P Q R T : Set ℂ} {z d e : ℂ}

theorem Region.closed (hp : Region P) : IsClosed P := by
  obtain ⟨K,hf,hk,rfl⟩ := hp
  exact hf.isClosed_sUnion (fun C hc => (hk C hc).body.closed)

theorem touch_sUnion {K : Set (Set ℂ)} (hf : K.Finite) :
    Touch (⋃₀ K) z d e ↔ ∃ C ∈ K, Touch C z d e := frequently_exists_finite hf

theorem Region.inside (hp : Region P) (hne : (e/d).im ≠ 0) (h : Touch P z d e) :
    ∀ᶠ w in probe z d e, w ∈ interior P := by
  obtain ⟨K,hf,hk,rfl⟩ := hp
  obtain ⟨C,hc,h⟩ := (touch_sUnion hf).mp h
  have hb := (hk C hc).body
  exact (sector_inside hb (h.ray hb.closed) (h.side hne)).mono fun _ hw =>
    interior_mono (subset_sUnion_of_mem hc) hw

open Classical in
def bit (A : Prop) : ℤ := if A then 1 else 0

@[simp] theorem bit_true {A : Prop} (h : A) : bit A = 1 := ite_eq_left h
@[simp] theorem bit_false {A : Prop} (h : ¬A) : bit A = 0 := ite_eq_right h

def jump (P : Set ℂ) (z d : ℂ) : ℤ := bit (Touch P z d (d*I)) - bit (Touch P z d (-(d*I)))

def tip (P : Set ℂ) (z d : ℂ) : ℤ := -(jump P z d + jump P z (-d))

theorem left_ne (hd : d ≠ 0) : (d*I/d).im ≠ 0 := by rw [mul_comm,mul_div_cancel_right₀ _ hd,I_im]; exact one_ne_zero

theorem right_ne (hd : d ≠ 0) : (-(d*I)/d).im ≠ 0 := by rw [neg_div,neg_im]; exact neg_ne_zero.mpr (left_ne hd)

structure Tiles (T P Q R : Set ℂ) : Prop where
  first : Region P
  second : Region Q
  third : Region R
  cover : P ∪ Q ∪ R = T
  ab : Disjoint (interior P) (interior Q)
  ac : Disjoint (interior P) (interior R)
  bc : Disjoint (interior Q) (interior R)

private theorem sep (hp : Region P) (hq : Region Q) (h : Disjoint (interior P) (interior Q))
    (hne : (e/d).im ≠ 0) (a : Touch P z d e) (b : Touch Q z d e) : False := by
  obtain ⟨_,hx,hy⟩ := ((hp.inside hne a).and (hq.inside hne b)).exists
  exact disjoint_left.mp h hx hy

theorem Tiles.add_bit (h : Tiles T P Q R) (z : ℂ) (hne : (e/d).im ≠ 0) :
    bit (Touch P z d e) + bit (Touch Q z d e) + bit (Touch R z d e) = bit (Touch T z d e) := by
  classical
  have he : Touch T z d e ↔ (Touch P z d e ∨ Touch Q z d e) ∨ Touch R z d e := by
    simp only [← h.cover,Touch,mem_union,frequently_or_distrib]
  have ha := sep (z := z) h.first h.second h.ab hne
  have hb := sep (z := z) h.first h.third h.ac hne
  have hc := sep (z := z) h.second h.third h.bc hne
  have bor {A B : Prop} (h : A → B → False) : bit (A ∨ B) = bit A + bit B := by
    by_cases ha : A
    · rw [bit_true (Or.inl ha),bit_true ha,bit_false (h ha),add_zero]
    · rw [or_iff_right ha,bit_false ha,zero_add]
  rw [he,bor (fun s => s.elim hb hc),bor ha]

theorem Tiles.add_jump (h : Tiles T P Q R) (z : ℂ) (hd : d ≠ 0) :
    jump P z d + jump Q z d + jump R z d = jump T z d := by
  unfold jump
  rw [← h.add_bit z (left_ne hd),← h.add_bit z (right_ne hd)]; abel

theorem Tiles.add_tip (h : Tiles T P Q R) (z : ℂ) (hd : d ≠ 0) :
    tip P z d + tip Q z d + tip R z d = tip T z d := by
  unfold tip
  rw [← h.add_jump z hd,← h.add_jump z (neg_ne_zero.mpr hd)]; abel
end RegThree
