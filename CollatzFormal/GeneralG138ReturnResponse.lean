import CollatzFormal.GeneralG105FiniteGibbsCalculus
import Mathlib
open scoped BigOperators

namespace CollatzFormal.GeneralG138
variable {ι κ : Type*}

/-- Weighted interval returns can be summed either by interval or by
divisor label. The finite label set and weights are explicit. -/
theorem weighted_return_sum (S : Finset ι) (P : Finset κ)
    (w : κ → ℝ) (I : ι → κ → ℝ) :
    (∑ i ∈ S, ∑ p ∈ P, w p*I i p) =
    ∑ p ∈ P, w p*(∑ i ∈ S, I i p) := by
  calc
    _ = ∑ p ∈ P, ∑ i ∈ S, w p*I i p := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.mul_sum]

/-- Static response to a field conjugate to the total return observable,
specialized to the already certified finite Gibbs calculus. -/
theorem return_response (S : Finset ι) (b F : ι → ℝ)
    (P : Finset κ) (w : κ → ℝ) (I : ι → κ → ℝ)
    (t : ℝ) (hS : S.Nonempty) :
    HasDerivAt
      (GeneralG105.mean S b (fun i => ∑ p ∈ P, w p*I i p) F)
      (GeneralG105.mean S b (fun i => ∑ p ∈ P, w p*I i p)
        (fun i => F i*(∑ p ∈ P, w p*I i p)) t -
       GeneralG105.mean S b (fun i => ∑ p ∈ P, w p*I i p) F t *
       GeneralG105.mean S b (fun i => ∑ p ∈ P, w p*I i p)
        (fun i => ∑ p ∈ P, w p*I i p) t) t :=
  GeneralG105.fluctuation_response S b (fun i => ∑ p ∈ P, w p*I i p) F t hS

end CollatzFormal.GeneralG138

#print axioms CollatzFormal.GeneralG138.weighted_return_sum
#print axioms CollatzFormal.GeneralG138.return_response
