module

public import OddFour.Triangle
public import OddFour.General

@[expose] public section

namespace OddFour

/-- Every regular polygon with an odd number of sides admits a dissection
into four congruent finite unions of closed convex polygons. -/
theorem odd : OddStatement := by
  intro n hn ho
  by_cases h : n = 3
  · exact h.symm ▸ three
  have h5 : 5 ≤ n := by obtain ⟨k,hk⟩ := ho; omega
  obtain ⟨M,_,_,P,hP⟩ := general h5 ho
  exact ⟨P,motions n M,hP⟩

end OddFour
