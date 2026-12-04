import CollatzFormal.GeneralG119ScaleEntropy

namespace CollatzFormal.GeneralG123

/-- The linear divisor-fiber exponent, including a logarithmic gap loss. -/
theorem linear_exponent (s l g alpha eta L : ℝ) :
    Real.exp (s*g+eta) * Real.exp (alpha*(s+l)) /
      Real.exp ((s+l)*g-L) =
      Real.exp (alpha*(s+l)-l*g+eta+L) := by
  rw [← Real.exp_add, ← Real.exp_sub]
  congr 1 <;> ring

/-- Log-count inequality with a positive divisor budget. -/
theorem log_divisor_budget (M B X : ℝ)
    (hM : 0 < M) (hB : 0 < B) (hX : 0 ≤ X)
    (h : M ≤ B*(1+X)) :
    Real.log M ≤ Real.log B + Real.log (1+X) := by
  have h1 : 0 < 1+X := by linarith
  have hh := Real.log_le_log hM h
  rw [Real.log_mul (ne_of_gt hB) (ne_of_gt h1)] at hh
  exact hh

/-- Intersection of the quadratic packing and linear divisor budgets. -/
theorem combined_budget (M W Q G B : ℝ)
    (h1 : M ≤ 1+W*Q^2/G) (h2 : M ≤ B*(1+W*Q/G)) :
    M ≤ min (1+W*Q^2/G) (B*(1+W*Q/G)) :=
  le_min h1 h2

end CollatzFormal.GeneralG123

#print axioms CollatzFormal.GeneralG123.linear_exponent
#print axioms CollatzFormal.GeneralG123.log_divisor_budget
#print axioms CollatzFormal.GeneralG123.combined_budget
