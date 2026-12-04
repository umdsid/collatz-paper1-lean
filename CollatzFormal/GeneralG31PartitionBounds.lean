import CollatzFormal.GeneralG29ActualDenominator

open scoped BigOperators
namespace CollatzFormal.GeneralG31
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG29

noncomputable def weight (beta t : ℝ) (w : List ℕ) : ℝ :=
    Real.exp (-beta*(valuationTotal w : ℝ)*Real.log 2+t*Real.log (denominator w : ℝ))

noncomputable def partition (W : Finset (List ℕ)) (beta t : ℝ) : ℝ := ∑ w ∈ W, weight beta t w

theorem partition_mono (W V : Finset (List ℕ)) (beta t : ℝ) (h : W ⊆ V) :
    partition W beta t ≤ partition V beta t := by
  unfold partition
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun w _ _ => Real.exp_nonneg _)

theorem partition_ground_lower (W : Finset (List ℕ)) (r : ℕ) (beta t : ℝ)
    (hw : List.replicate r 1 ∈ W) (hQ : denominator (List.replicate r 1) = 1) :
    Real.exp (-beta*(r:ℝ)*Real.log 2) ≤ partition W beta t := by
  have h := Finset.single_le_sum (f := weight beta t) (fun w _ => Real.exp_nonneg _) hw
  unfold weight at h
  rw [CollatzFormal.GeneralG09.all_one_total,hQ] at h
  simpa [partition, weight] using h

theorem positive_source_two_branches (a b t : ℝ) (ht : 0 ≤ t) :
    Real.exp (t*max a b) ≤ Real.exp (t*a)+Real.exp (t*b) := by
  by_cases h : a ≤ b
  · rw [max_eq_right h]
    linarith [Real.exp_nonneg (t*a)]
  · rw [max_eq_left (le_of_not_ge h)]
    linarith [Real.exp_nonneg (t*b)]

theorem ground_lower_unconditional (W : Finset (List ℕ)) (r : ℕ) (beta t : ℝ)
    (hw : List.replicate (r+1) 1 ∈ W) :
    Real.exp (-beta*((r+1:ℕ):ℝ)*Real.log 2) ≤ partition W beta t := by
  exact partition_ground_lower W (r+1) beta t hw (denominator_all_one r)

end CollatzFormal.GeneralG31

#print axioms CollatzFormal.GeneralG31.partition_mono
#print axioms CollatzFormal.GeneralG31.partition_ground_lower
#print axioms CollatzFormal.GeneralG31.positive_source_two_branches
#print axioms CollatzFormal.GeneralG31.ground_lower_unconditional
