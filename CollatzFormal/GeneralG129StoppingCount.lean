import CollatzFormal.GeneralG127StoppingFiber
import CollatzFormal.GeneralG124ConditionalEntropy

open scoped BigOperators
namespace CollatzFormal.GeneralG129

/-- A stopping code that is injective into denominator and prefix labels. -/
theorem code_card {X D P : Type*} [Fintype X] [Fintype D] [Fintype P]
    (f : X → D × P) (hf : Function.Injective f) :
    Fintype.card X ≤ Fintype.card D * Fintype.card P := by
  simpa only [Fintype.card_prod] using Fintype.card_le_of_injective f hf

/-- Aggregate a finite set of stopping-prefix counts bounded by a common cap. -/
theorem prefix_count {ι : Type*} (S : Finset ι) (N : ι → ℝ) (M : ℝ)
    (h : ∀ i ∈ S, N i ≤ M) :
    (∑ i ∈ S, N i) ≤ (S.card : ℝ)*M := by
  calc
    _ ≤ ∑ _i ∈ S, M := Finset.sum_le_sum h
    _ = _ := by simp [nsmul_eq_mul]

/-- Logarithmic stopping-code budget, with denominator and overshoot costs explicit. -/
theorem log_code (N D P A : ℝ) (hN : 0 < N) (hD : 0 < D)
    (hP : 0 < P) (hA : 0 < A) (h : N ≤ D*P*A) :
    Real.log N ≤ Real.log D+Real.log P+Real.log A := by
  have hh := Real.log_le_log hN h
  rw [Real.log_mul (ne_of_gt (mul_pos hD hP)) (ne_of_gt hA),
    Real.log_mul (ne_of_gt hD) (ne_of_gt hP)] at hh
  exact hh

end CollatzFormal.GeneralG129

#print axioms CollatzFormal.GeneralG129.code_card
#print axioms CollatzFormal.GeneralG129.prefix_count
#print axioms CollatzFormal.GeneralG129.log_code
