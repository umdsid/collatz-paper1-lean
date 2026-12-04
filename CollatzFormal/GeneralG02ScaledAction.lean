import Mathlib
open scoped BigOperators

namespace CollatzFormal.GeneralG02

/-- Telescope the exact scaled affine orbit identity. -/
theorem scaled_action (x z : ℕ → ℝ)
    (hstep : ∀ j, x (j+1) * z (j+1) = x j * z j + z j / 3) (r : ℕ) :
    x r * z r = x 0 * z 0 + (∑ j ∈ Finset.range r, z j) / 3 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [hstep r, ih, Finset.sum_range_succ]
    ring

theorem negative_occupation (x z : ℕ → ℝ) (n : ℝ)
    (hstep : ∀ j, x (j+1) * z (j+1) = x j * z j + z j / 3)
    (hinit : x 0 * z 0 = n) (r : ℕ) (hneg : x r * z r < 0) :
    (∑ j ∈ Finset.range r, z j) < -3*n := by
  have h := scaled_action x z hstep r
  rw [hinit] at h
  linarith

theorem denominator_separation_algebra (A D G Q n r : ℝ)
    (hD : 0 ≤ D) (hQ : 0 ≤ Q) (hgap : Q*G = |A-D|)
    (hdisp : G*D ≤ n*(r+2)*max A D) :
    D*|A-D| ≤ Q*n*(r+2)*max A D := by
  calc
    D*|A-D| = Q*(G*D) := by rw [← hgap]; ring
    _ ≤ Q*(n*(r+2)*max A D) := mul_le_mul_of_nonneg_left hdisp hQ
    _ = Q*n*(r+2)*max A D := by ring

end CollatzFormal.GeneralG02

#print axioms CollatzFormal.GeneralG02.scaled_action
#print axioms CollatzFormal.GeneralG02.negative_occupation
#print axioms CollatzFormal.GeneralG02.denominator_separation_algebra
