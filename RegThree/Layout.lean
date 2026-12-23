module

public import RegThree.Motion

@[expose] public section

noncomputable section
/-! Number the three copies. A coincidence of a centre and a corner in pulled-back
coordinates would already give the forbidden partner. -/
namespace RegThree
open Set Complex

structure Layout (n : ℕ) where
  P : Set ℂ
  f : Fin 3 → Iso
  shape : Region P
  thick : (interior P).Nonempty
  cover : (⋃ i, f i '' P) = frame n 1
  apart : Pairwise fun i j => Disjoint (interior (f i '' P)) (interior (f j '' P))

namespace Layout
variable {n : ℕ} (L : Layout n)

def part (i : Fin 3) := L.f i '' L.P

def center (i : Fin 3) := (L.f i).symm 0

theorem region (i) : Region (L.part i) := L.shape.image _

theorem sub (i) : L.part i ⊆ frame n 1 := L.cover ▸ subset_iUnion (fun j => L.part j) i

include L in
theorem full : (interior (frame n 1)).Nonempty :=
  (show (interior (L.part 0)).Nonempty by rw [part,← iso_int]; exact L.thick.image _).mono
    (interior_mono (L.sub _))

theorem covered {w} (hw : w ∈ frame n 1) : ∃ i, w ∈ L.part i := by
  rw [← L.cover] at hw; exact mem_iUnion.mp hw

theorem tiles {i j : Fin 3} (hij : i ≠ j) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ Tiles (frame n 1) (L.part i) (L.part j) (L.part k) := by
  have third : ∀ i j : Fin 3, i ≠ j →
      ∃ k, k ≠ i ∧ k ≠ j ∧ ∀ m, m = i ∨ m = j ∨ m = k := by decide
  obtain ⟨k,hki,hkj,all⟩ := third i j hij
  refine ⟨k,hki,hkj,L.region _,L.region _,L.region _,?_,L.apart hij,L.apart hki.symm,L.apart hkj.symm⟩
  refine Subset.antisymm (union_subset (union_subset (L.sub _) (L.sub _)) (L.sub _)) fun z hz => ?_
  obtain ⟨m,hm⟩ := L.covered hz
  rcases all m with rfl|rfl|rfl
  · exact .inl (.inl hm)
  · exact .inl (.inr hm)
  · exact .inr hm

def rel (i j : Fin 3) : Iso := (L.f i).symm.trans (L.f j)

theorem rel_part (i j) : L.rel i j '' L.part i = L.part j := by
  simp [rel,part,image_image]

def Separate : Prop := ∀ (i j : Fin 3) (z : ℂ), z ∈ L.P → L.center i = L.center j →
  L.f i z ∈ crown n 1 → L.f j z ∈ crown n 1 → i = j

end Layout
end RegThree

/-! Extremize in n rotated directions, breaking ties at either end of a face. -/
namespace RegThree
open Set Complex

def along (d : ℂ) : ℂ →ₗ[ℝ] ℝ where
  toFun z := (z/d).re
  map_add' x y := by simp [add_div]
  map_smul' c x := by simp [real_smul,mul_div_assoc]

@[simp] theorem along_self {d : ℂ} (hd : d ≠ 0) : along d d = 1 := by
  change (d/d).re = 1; rw [div_self hd,one_re]

structure Wins (b : Bool) (V : Set ℂ) (x d : ℂ) : Prop where
  mem : x ∈ V
  low : Low V x d
  tie : ∀ z ∈ V, height d z = height d x →
    if b then along d x ≤ along d z else along d z ≤ along d x

variable {b : Bool} {V P : Set ℂ} {x y z d u : ℂ} {n : ℕ}

theorem Wins.unique (hx : Wins b V x d) (hy : Wins b V y d) (hd : d ≠ 0) : x = y := by
  have he := le_antisymm (hx.low _ hy.mem) (hy.low _ hx.mem)
  have h₁ := hx.tie _ hy.mem he.symm
  have h₂ := hy.tie _ hx.mem he
  have hh : along d x = along d y := by
    cases b
    · exact le_antisymm h₂ h₁
    · exact le_antisymm h₁ h₂
  exact (div_left_inj₀ hd).mp (Complex.ext hh he)

theorem Wins.hull (h : Wins b V x d) : Wins b (convexHull ℝ V) x d := by
  have hv := h.low
  refine ⟨subset_convexHull ℝ _ h.mem,fun _ hz => convexHull_min (show V ⊆ {z | height d x ≤ height d z} from
    fun w hw => hv w hw) (convex_halfSpace_ge (height d).isLinear _) hz,fun z hz he => ?_⟩
  have hm := cut_hull hv hz he
  have hc : Convex ℝ {w | if b then along d x ≤ along d w else along d w ≤ along d x} := by
    cases b
    · exact convex_halfSpace_le (along d).isLinear _
    · exact convex_halfSpace_ge (along d).isLinear _
  exact convexHull_min (s := {w ∈ V | height d w = height d x}) (fun w hw => h.tie w hw.1 hw.2) hc hm

theorem Wins.shifted (h : Wins b V x d) (c : ℂ) (hs : P ⊆ shift c V) (hx : c+x ∈ P) :
    Wins b P (c+x) d := by
  refine ⟨hx,fun z hz => ?_,fun z hz he => ?_⟩
  · obtain ⟨w,hw,rfl⟩ := hs hz; rw [map_add,map_add]; exact add_le_add_right (h.low w hw) _
  · obtain ⟨w,hw,rfl⟩ := hs hz
    rw [map_add,map_add,add_right_inj] at he
    cases b <;> simpa using h.tie _ hw he

theorem crown_unit (hn : 0 < n) (hy : ‖y‖ = 1) (hx : x ∈ crown n y) : ‖x‖ = 1 := by
  have hy' := norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)
  have h : (x/y)^n = 1 := by rw [div_pow,show x^n = y^n from hx,div_self (pow_ne_zero _ hy')]
  simpa [norm_div,hy] using norm_eq_one_of_pow_eq_one h hn.ne'

theorem crown_div (hy : y ≠ 0) (hx : x ∈ crown n y) (hz : z ∈ crown n y) :
    x/z ∈ crown n 1 := by
  change (x/z)^n = 1^n
  rw [div_pow,show x^n = y^n from hx,show z^n = y^n from hz,div_self (pow_ne_zero _ hy),one_pow]

theorem crown_mul (hu : u ∈ crown n 1) (hx : x ∈ crown n y) : u*x ∈ crown n y := by
  change (u*x)^n = y^n
  rw [mul_pow,show u^n = 1^n from hu,one_pow,one_mul]; exact hx

theorem crown_rotate (hn : 0 < n) (hu : u ∈ crown n 1)
    (h : Wins b (crown n y) x d) : Wins b (frame n y) (u*x) (u*d) := by
  have hu' := crown_ne hu hn one_ne_zero
  have hd (z) : height (u*d) (u*z) = height d z := congrArg im (mul_div_mul_left z d hu')
  have ha (z) : along (u*d) (u*z) = along d z := congrArg re (mul_div_mul_left z d hu')
  have split (z) (hz : z ∈ crown n y) : ∃ w ∈ crown n y, u*w = z := by
    refine ⟨z/u,?_,mul_div_cancel₀ _ hu'⟩
    change (z/u)^n = _
    rw [div_pow,show u^n = 1^n from hu,one_pow,div_one]; exact hz
  apply Wins.hull
  refine ⟨crown_mul hu h.mem,fun z hz => ?_,fun z hz he => ?_⟩
  · obtain ⟨w,hw,rfl⟩ := split z hz; rw [hd,hd]; exact h.low w hw
  · obtain ⟨w,hw,rfl⟩ := split z hz; rw [hd,hd] at he; rw [ha,ha]; exact h.tie _ hw he

theorem finite_winner (hf : V.Finite) (hv : V.Nonempty) (d : ℂ) (b : Bool) : ∃ x, Wins b V x d := by
  let key := fun z => toLex (height d z, if b then along d z else -along d z)
  obtain ⟨x,hx,hm⟩ := exists_min_image _ key hf hv
  simp only [key,Prod.Lex.toLex_le_toLex] at hm
  refine ⟨x,hx,fun z hz => (hm z hz).elim le_of_lt (fun h => h.1.le),fun z hz he => ?_⟩
  have hh := ((hm z hz).resolve_left he.symm.not_lt).2
  cases b <;> simpa using hh

theorem winner (hn : 0 < n) (hy : y ≠ 0) (d : ℂ) (b : Bool) : ∃ x, Wins b (crown n y) x d := by
  have hf : (crown n y).Finite := by
    apply ((crown_finite hn).image (fun z => z*y)).subset
    exact fun z hz => ⟨z/y,crown_div hy hz (show y ∈ crown n y from rfl),div_mul_cancel₀ _ hy⟩
  exact finite_winner hf ⟨y,rfl⟩ d b
end RegThree
