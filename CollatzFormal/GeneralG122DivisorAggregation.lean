import CollatzFormal.GeneralG117MixturePacking

open scoped BigOperators
namespace CollatzFormal.GeneralG122

/-- Aggregation over the distinct nonempty denominator fibers. -/
theorem sum_fiber_bound {ι : Type*} (T : Finset ι)
    (M D : ι → ℝ) (W G : ℝ)
    (h : ∀ i ∈ T, M i ≤ 1+W*D i/G) :
    (∑ i ∈ T, M i) ≤ (∑ i ∈ T, (1+W*D i/G)) :=
  Finset.sum_le_sum h

/-- Uniform cutoff and number-of-fibers budget. -/
theorem uniform_fiber_bound {ι : Type*} (T : Finset ι)
    (M D : ι → ℝ) (W G Q : ℝ)
    (hW : 0 ≤ W) (hG : 0 < G)
    (hD : ∀ i ∈ T, D i ≤ Q)
    (hM : ∀ i ∈ T, M i ≤ 1+W*D i/G) :
    (∑ i ∈ T, M i) ≤ (T.card : ℝ)*(1+W*Q/G) := by
  calc
    (∑ i ∈ T, M i) ≤ ∑ i ∈ T, (1+W*Q/G) := by
      apply Finset.sum_le_sum
      intro i hi
      have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hD i hi) hW) hG.le
      linarith [hM i hi]
    _ = _ := by simp [nsmul_eq_mul] <;> ring

/-- When every fiber contains at most one numerator, total count is at most the fiber count. -/
theorem unique_fiber_count {ι : Type*} (T : Finset ι) (M : ι → ℝ)
    (hM : ∀ i ∈ T, M i ≤ 1) :
    (∑ i ∈ T, M i) ≤ (T.card : ℝ) := by
  calc
    (∑ i ∈ T, M i) ≤ ∑ _i ∈ T, (1 : ℝ) := Finset.sum_le_sum hM
    _ = _ := by simp [nsmul_eq_mul]

end CollatzFormal.GeneralG122

#print axioms CollatzFormal.GeneralG122.sum_fiber_bound
#print axioms CollatzFormal.GeneralG122.uniform_fiber_bound
#print axioms CollatzFormal.GeneralG122.unique_fiber_count
