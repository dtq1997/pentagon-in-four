module

public import RegThree.Intercept
public import RegThree.Transfer

@[expose] public section

namespace RegThree

/-- A regular polygon admitting three congruent polygonal parts is a square
or has a number of sides divisible by three. -/
theorem necessary : Necessary := by
  intro n hn h
  by_cases h3 : 3 ∣ n
  · exact .inr h3
  left; by_contra h4
  have h5 : 5 ≤ n := by omega
  obtain ⟨L⟩ := h.layout (by omega)
  exact Layout.force n h5 L (L.separate h5 h3)

end RegThree
