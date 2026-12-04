import CollatzFormal.GeneralG123ContinuationEntropy

open scoped BigOperators
namespace CollatzFormal.GeneralG126

/-- Each normalized suffix contribution is bounded by the prefix growth budget. -/
theorem suffix_term (H Hs : ℝ) (h : 0 ≤ H) :
    Real.exp (Hs-H) ≤ Real.exp Hs := by
  apply Real.exp_le_exp.mpr
  linarith

theorem suffix_sum {ι : Type*} (S : Finset ι) (H : ι → ℝ) (Hs : ℝ)
    (h : ∀ i ∈ S, 0 ≤ H i) :
    (∑ i ∈ S, Real.exp (Hs-H i)) ≤ (S.card : ℝ)*Real.exp Hs := by
  calc
    _ ≤ ∑ _i ∈ S, Real.exp Hs :=
      Finset.sum_le_sum (fun i hi => suffix_term (H i) Hs (h i hi))
    _ = _ := by simp [nsmul_eq_mul]

/-- Reverse fiber bound in exponential coordinates. -/
theorem reverse_exponent (r j h g alpha L : ℝ) :
    Real.exp (r*g-j*h) * Real.exp (alpha*r) /
      Real.exp (r*g-L) = Real.exp (alpha*r-j*h+L) := by
  rw [← Real.exp_add, ← Real.exp_sub]
  congr 1 <;> ring

/-- Middle-block budget combines the exterior prefix and suffix costs. -/
theorem middle_exponent (r j h l g alpha L : ℝ) :
    Real.exp (r*g-j*h-l*g) * Real.exp (alpha*r) /
      Real.exp (r*g-L) = Real.exp (alpha*r-j*h-l*g+L) := by
  rw [← Real.exp_add, ← Real.exp_sub]
  congr 1 <;> ring

end CollatzFormal.GeneralG126

#print axioms CollatzFormal.GeneralG126.suffix_term
#print axioms CollatzFormal.GeneralG126.suffix_sum
#print axioms CollatzFormal.GeneralG126.reverse_exponent
#print axioms CollatzFormal.GeneralG126.middle_exponent
