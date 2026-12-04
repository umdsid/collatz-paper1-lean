import Mathlib

namespace CollatzFormal.GeneralG16

/-- A maximum of an arbitrary integer-valued finite walk exists. -/
theorem finite_walk_max (X : ℕ → ℤ) (r : ℕ) :
    ∃ j ≤ r, ∀ i ≤ r, X i ≤ X j := by
  induction r with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    intro i hi
    have : i = 0 := by omega
    subst i
    exact le_rfl
  | succ r ih =>
    obtain ⟨j, hj, hmax⟩ := ih
    by_cases h : X (r+1) ≤ X j
    · refine ⟨j, by omega, ?_⟩
      intro i hi
      by_cases h' : i ≤ r
      · exact hmax i h'
      · have : i = r+1 := by omega
        subst i
        exact h
    · refine ⟨r+1, le_rfl, ?_⟩
      intro i hi
      by_cases h' : i ≤ r
      · exact (hmax i h').trans (le_of_lt (lt_of_not_ge h))
      · have : i = r+1 := by omega
        subst i
        exact le_rfl

/-- Integer-scaled centered sums after a cyclic cut. The seam correction
vanishes when the full centered sum is zero. -/
def cutWalk (X : ℕ → ℤ) (r j i : ℕ) : ℤ :=
  if j+i ≤ r then X (j+i) - X j
  else X r - X j + X (j+i-r) - X 0

theorem centered_cut_nonpositive (X : ℕ → ℤ) (r : ℕ)
    (hclosed : X r = X 0) :
    ∃ j ≤ r, ∀ i ≤ r, cutWalk X r j i ≤ 0 := by
  obtain ⟨j, hj, hmax⟩ := finite_walk_max X r
  refine ⟨j, hj, ?_⟩
  intro i hi
  unfold cutWalk
  split_ifs with h
  · exact sub_nonpos.mpr (hmax _ h)
  · have hx := hmax (j+i-r) (by omega)
    omega

/-- A suffix of a nonpositive centered walk has nonnegative excess,
and its partial excess never exceeds its terminal excess. -/
theorem suffix_centered_bound (X : ℕ → ℤ) (r l : ℕ)
    (hl : l ≤ r) (hfinal : X r = 0)
    (hwall : ∀ i ≤ r, X i ≤ 0) :
    0 ≤ X r - X (r-l) ∧
    ∀ j ≤ l, X (r-l+j) - X (r-l) ≤ X r - X (r-l) := by
  constructor
  · have hx := hwall (r-l) (by omega)
    omega
  · intro j hj
    have hx := hwall (r-l+j) (by omega)
    omega

end CollatzFormal.GeneralG16

#print axioms CollatzFormal.GeneralG16.finite_walk_max
#print axioms CollatzFormal.GeneralG16.centered_cut_nonpositive
#print axioms CollatzFormal.GeneralG16.suffix_centered_bound
