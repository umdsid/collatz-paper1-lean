import CollatzFormal.GeneralG109HiddenFluctuations

open scoped BigOperators
namespace CollatzFormal.GeneralG124

/-- Weighted continuation-class summation, with no independence assumption. -/
theorem weighted_fiber_bound {ι : Type*} (T : Finset ι)
    (w M B : ι → ℝ) (hw : ∀ i ∈ T, 0 ≤ w i)
    (hM : ∀ i ∈ T, M i ≤ B i) :
    (∑ i ∈ T, w i*M i) ≤ ∑ i ∈ T, w i*B i := by
  exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hM i hi) (hw i hi))

/-- A conditional probability row contributes marginal entropy plus conditional entropy.
Positive entries are assumed; zero entries can be omitted from the row. -/
theorem row_entropy {ι : Type*} (S : Finset ι) (p : ℝ) (q : ι → ℝ)
    (hp : 0 < p) (hq : ∀ i ∈ S, 0 < q i)
    (hn : (∑ i ∈ S, q i) = 1) :
    (∑ i ∈ S, -(p*q i)*Real.log (p*q i)) =
      -p*Real.log p + p*(∑ i ∈ S, -(q i)*Real.log (q i)) := by
  have he : (∑ i ∈ S, -(p*q i)*Real.log (p*q i)) =
      ∑ i ∈ S, (q i*(-p*Real.log p) + p*(-(q i)*Real.log (q i))) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Real.log_mul (ne_of_gt hp) (ne_of_gt (hq i hi))]
    ring
  rw [he,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,hn,one_mul]

/-- Entropy chain rule for a finite collection of conditional rows. -/
theorem grouped_entropy {ι κ : Type*} (T : Finset κ) (S : κ → Finset ι)
    (p : κ → ℝ) (q : κ → ι → ℝ)
    (hp : ∀ j ∈ T, 0 < p j)
    (hq : ∀ j ∈ T, ∀ i ∈ S j, 0 < q j i)
    (hn : ∀ j ∈ T, (∑ i ∈ S j, q j i) = 1) :
    (∑ j ∈ T, ∑ i ∈ S j, -(p j*q j i)*Real.log (p j*q j i)) =
      (∑ j ∈ T, -p j*Real.log (p j)) +
      (∑ j ∈ T, p j*(∑ i ∈ S j, -(q j i)*Real.log (q j i))) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  exact row_entropy (S j) (p j) (q j) (hp j hj) (hq j hj) (hn j hj)

end CollatzFormal.GeneralG124

#print axioms CollatzFormal.GeneralG124.weighted_fiber_bound
#print axioms CollatzFormal.GeneralG124.row_entropy
#print axioms CollatzFormal.GeneralG124.grouped_entropy
