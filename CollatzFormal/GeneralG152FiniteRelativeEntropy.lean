import Mathlib
open scoped BigOperators
namespace CollatzFormal.GeneralG152
variable {ι : Type*}

noncomputable def relativeEntropy (S : Finset ι) (p q : ι → ℝ) : ℝ :=
  ∑ i ∈ S, p i * Real.log (p i / q i)

/-- Scalar Gibbs inequality, with positive probabilities. -/
theorem scalar_gibbs (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    p-q ≤ p*Real.log (p/q) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
  have hm := mul_le_mul_of_nonneg_left h hp.le
  rw [Real.log_div hq.ne' hp.ne'] at hm
  rw [Real.log_div hp.ne' hq.ne']
  have he : p*(q/p-1)=q-p := by field_simp [hp.ne'] <;> ring
  rw [he] at hm
  nlinarith only [hm]

theorem relativeEntropy_nonneg (S : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ S, 0 < p i) (hq : ∀ i ∈ S, 0 < q i)
    (hm : (∑ i ∈ S, p i) = (∑ i ∈ S, q i)) :
    0 ≤ relativeEntropy S p q := by
  unfold relativeEntropy
  calc
    0 = ∑ i ∈ S, (p i-q i) := by rw [Finset.sum_sub_distrib,hm,sub_self]
    _ ≤ _ := Finset.sum_le_sum (fun i hi => scalar_gibbs _ _ (hp i hi) (hq i hi))

/-- Exact free-energy excess for normalized positive laws and the canonical log density. -/
theorem free_energy_excess (S : Finset ι) (p q H : ι → ℝ) (T F : ℝ)
    (hT : 0 < T) (hp : ∀ i ∈ S, 0 < p i) (hq : ∀ i ∈ S, 0 < q i)
    (hn : (∑ i ∈ S, p i)=1)
    (hc : ∀ i ∈ S, T*Real.log (q i)=F-H i) :
    (∑ i ∈ S, p i*(H i+T*Real.log (p i)))-F = T*relativeEntropy S p q := by
  have hsum : (∑ i ∈ S, p i*(H i+T*Real.log (p i))) =
      ∑ i ∈ S, (T*(p i*Real.log (p i/q i))+p i*F) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Real.log_div (hp i hi).ne' (hq i hi).ne']
    have he := congrArg (fun x : ℝ => p i*x) (hc i hi)
    nlinarith only [he]
  unfold relativeEntropy
  rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hn, one_mul]
  ring
end CollatzFormal.GeneralG152
#print axioms CollatzFormal.GeneralG152.scalar_gibbs
#print axioms CollatzFormal.GeneralG152.relativeEntropy_nonneg
#print axioms CollatzFormal.GeneralG152.free_energy_excess
