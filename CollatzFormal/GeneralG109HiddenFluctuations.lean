import CollatzFormal.GeneralG106Susceptibility

open scoped BigOperators
namespace CollatzFormal.GeneralG109
variable {ι κ : Type*}

/-- Unnormalized within-cell moments; no arbitrary reconstruction of a merged cell. -/
noncomputable def cellMass (S : Finset ι) (p : ι → ℝ) : ℝ := ∑ i ∈ S, p i
noncomputable def cellMean (S : Finset ι) (p X : ι → ℝ) : ℝ :=
  (∑ i ∈ S, p i * X i) / cellMass S p

 theorem cell_centered_zero (S : Finset ι) (p X : ι → ℝ) (hp : cellMass S p ≠ 0) :
    (∑ i ∈ S, p i*(X i-cellMean S p X)) = 0 := by
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  unfold cellMean
  change (∑ i ∈ S, p i*X i) - cellMass S p*((∑ i ∈ S, p i*X i)/cellMass S p) = 0
  field_simp [hp] <;> ring

 theorem cell_variance_decomp (S : Finset ι) (p X : ι → ℝ) (m : ℝ)
    (hp : cellMass S p ≠ 0) :
    (∑ i ∈ S, p i*(X i-m)^2) =
      (∑ i ∈ S, p i*(X i-cellMean S p X)^2) + cellMass S p*(cellMean S p X-m)^2 := by
  let c := cellMean S p X
  have he : (∑ i ∈ S, p i*(X i-m)^2) =
      ∑ i ∈ S, (p i*(X i-c)^2 + p i*(c-m)^2 + (p i*(X i-c))*(2*(c-m))) := by
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [he]
  simp only [Finset.sum_add_distrib,← Finset.sum_mul]
  change _ + cellMass S p*(c-m)^2 + (∑ i ∈ S, p i*(X i-c))*(2*(c-m)) = _
  have hz : (∑ i ∈ S, p i*(X i-c)) = 0 := cell_centered_zero S p X hp
  rw [hz,zero_mul,add_zero]

/-- Total variance in a disjoint-cell representation of the retained microscopic ensemble. -/
 theorem grouped_variance_decomp (T : Finset κ) (cells : κ → Finset ι) (p X : ι → ℝ) (m : ℝ)
    (hp : ∀ j ∈ T, cellMass (cells j) p ≠ 0) :
    (∑ j ∈ T, ∑ i ∈ cells j, p i*(X i-m)^2) =
      (∑ j ∈ T, ∑ i ∈ cells j, p i*(X i-cellMean (cells j) p X)^2) +
      (∑ j ∈ T, cellMass (cells j) p*(cellMean (cells j) p X-m)^2) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  exact cell_variance_decomp (cells j) p X m (hp j hj)

 theorem hidden_variance_nonneg (T : Finset κ) (cells : κ → Finset ι) (p X : ι → ℝ)
    (hp : ∀ j ∈ T, ∀ i ∈ cells j, 0 ≤ p i) :
    0 ≤ ∑ j ∈ T, ∑ i ∈ cells j, p i*(X i-cellMean (cells j) p X)^2 := by
  exact Finset.sum_nonneg (fun j hj => Finset.sum_nonneg (fun i hi => mul_nonneg (hp j hj i hi) (sq_nonneg _)))

end CollatzFormal.GeneralG109

#print axioms CollatzFormal.GeneralG109.cell_centered_zero
#print axioms CollatzFormal.GeneralG109.cell_variance_decomp
#print axioms CollatzFormal.GeneralG109.grouped_variance_decomp
#print axioms CollatzFormal.GeneralG109.hidden_variance_nonneg
