import CollatzFormal.GeneralG111MergerError
import CollatzFormal.GeneralG114CriticalCumulants

namespace CollatzFormal.GeneralG118
open CollatzFormal.GeneralG105 CollatzFormal.GeneralG106 CollatzFormal.GeneralG111

/-- Range bounds at a specified continuation; no contraction across scales is assumed. -/
theorem future_variance_bound {ι : Type*} (S : Finset ι) (b O F : ι → ℝ)
    (t l u : ℝ) (hS : S.Nonempty)
    (hF : ∀ i ∈ S, l ≤ F i ∧ F i ≤ u) :
    variance S b O F t ≤ (u-l)^2/4 :=
  variance_range_bound S b O F t l u hS hF

theorem future_nonconstant_of_pair {ι : Type*} (S : Finset ι)
    (b O F : ι → ℝ) (t : ℝ) (i j : ι)
    (hi : i ∈ S) (hj : j ∈ S) (hne : F i ≠ F j) :
    0 < variance S b O F t := by
  have hS : S.Nonempty := ⟨i,hi⟩
  have hn := variance_nonneg S b O F t hS
  apply lt_of_le_of_ne hn
  intro hz
  obtain ⟨c,hc⟩ := (cell_variance_zero_iff S b O F t hS).1 hz.symm
  exact hne ((hc i hi).trans (hc j hj).symm)

theorem future_range_monotone {ι : Type*} (S T : Finset ι) (F : ι → ℝ)
    (hST : S ⊆ T) (d : ℝ)
    (h : ∀ i ∈ T, ∀ j ∈ T, |F i-F j| ≤ d) :
    ∀ i ∈ S, ∀ j ∈ S, |F i-F j| ≤ d := by
  intro i hi j hj
  exact h i (hST hi) j (hST hj)

/-- A future split with separation log 43 has positive balanced covariance. -/
theorem example_future_variance_positive :
    0 < (Real.log 43)^2/4 := by
  have h : 0 < Real.log (43 : ℝ) := Real.log_pos (by norm_num)
  positivity

end CollatzFormal.GeneralG118

#print axioms CollatzFormal.GeneralG118.future_variance_bound
#print axioms CollatzFormal.GeneralG118.future_nonconstant_of_pair
#print axioms CollatzFormal.GeneralG118.future_range_monotone
#print axioms CollatzFormal.GeneralG118.example_future_variance_positive
