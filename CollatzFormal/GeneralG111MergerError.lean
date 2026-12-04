import CollatzFormal.GeneralG110ConditionalPotential

open scoped BigOperators
namespace CollatzFormal.GeneralG111
open CollatzFormal.GeneralG105 CollatzFormal.GeneralG106 CollatzFormal.GeneralG110
variable {ι : Type*}

theorem mean_mono (S : Finset ι) (b O F G : ι → ℝ) (t : ℝ) (hS : S.Nonempty)
    (hFG : ∀ i ∈ S, F i ≤ G i) :
    mean S b O F t ≤ mean S b O G t := by
  unfold mean moment
  apply div_le_div_of_nonneg_right _ (partition_pos S b O t hS).le
  exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (hFG i hi) (Real.exp_nonneg _))

theorem mean_constant (S : Finset ι) (b O : ι → ℝ) (t c : ℝ) (hS : S.Nonempty) :
    mean S b O (fun _ => c) t = c := by
  have he : (fun _ : ι => c) = (fun _ : ι => c * 1) := by funext i; ring
  rw [he, mean_scale, mean_one S b O t hS, mul_one]

/-- The mean minimizes mean squared error, exactly. -/
theorem variance_about (S : Finset ι) (b O F : ι → ℝ) (t c : ℝ) (hS : S.Nonempty) :
    mean S b O (fun i => (F i-c)^2) t =
      variance S b O F t + (mean S b O F t-c)^2 := by
  have he : (fun i => (F i-c)^2) =
      (fun i => F i*F i + ((-2*c)*F i + c^2*1)) := by
    funext i
    ring
  rw [he]
  simp only [mean_add, mean_scale, mean_one S b O t hS]
  unfold variance covariance
  ring

/-- Uniform over the field, so this controls curvature between two fields. -/
theorem variance_range_bound (S : Finset ι) (b O F : ι → ℝ) (t l u : ℝ)
    (hS : S.Nonempty) (hF : ∀ i ∈ S, l ≤ F i ∧ F i ≤ u) :
    variance S b O F t ≤ (u-l)^2/4 := by
  let c := (l+u)/2
  have hsq : ∀ i ∈ S, (F i-c)^2 ≤ (u-l)^2/4 := by
    intro i hi
    have hm := mul_nonneg (sub_nonneg.mpr (hF i hi).1) (sub_nonneg.mpr (hF i hi).2)
    dsimp [c]
    nlinarith only [hm]
  have h := mean_mono S b O (fun i => (F i-c)^2) (fun _ => (u-l)^2/4) t hS hsq
  rw [mean_constant S b O t _ hS, variance_about S b O F t c hS] at h
  linarith only [h, sq_nonneg (mean S b O F t-c)]

theorem cell_curvature_range (S : Finset ι) (b O : ι → ℝ) (t l u : ℝ)
    (hS : S.Nonempty) (hO : ∀ i ∈ S, l ≤ O i ∧ O i ≤ u) :
    0 ≤ deriv (deriv (potential S b O)) t ∧
      deriv (deriv (potential S b O)) t ≤ (u-l)^2/4 := by
  rw [(cell_potential_curvature S b O t hS).deriv]
  exact ⟨variance_nonneg S b O O t hS, variance_range_bound S b O O t l u hS hO⟩

/-- Exact field increment, preserving all within-cell fluctuations. -/
theorem partition_shift (S : Finset ι) (b O : ι → ℝ) (t s : ℝ) :
    partition S b O (t+s) =
      moment S b O (fun i => Real.exp (s*O i)) t := by
  unfold partition moment
  apply Finset.sum_congr rfl
  intro i hi
  rw [one_mul, ← Real.exp_add]
  congr 1
  ring

theorem log_potential_increment (S : Finset ι) (b O : ι → ℝ) (t s : ℝ) (hS : S.Nonempty) :
    potential S b O (t+s)-potential S b O t =
      Real.log (mean S b O (fun i => Real.exp (s*O i)) t) := by
  unfold potential mean
  rw [← partition_shift S b O t s]
  exact (Real.log_div (partition_pos S b O (t+s) hS).ne'
    (partition_pos S b O t hS).ne').symm

theorem cell_variance_zero_iff (S : Finset ι) (b O F : ι → ℝ) (t : ℝ)
    (hS : S.Nonempty) :
    variance S b O F t = 0 ↔ ∃ c : ℝ, ∀ i ∈ S, F i = c := by
  constructor
  · intro h
    exact ⟨mean S b O F t, zero_variance_constant_on_cell S b O F t hS h⟩
  · rintro ⟨c,hc⟩
    have hlo := mean_mono S b O (fun _ => c) F t hS (fun i hi => (hc i hi).ge)
    have hhi := mean_mono S b O F (fun _ => c) t hS (fun i hi => (hc i hi).le)
    rw [mean_constant S b O t c hS] at hlo hhi
    have hm : mean S b O F t = c := le_antisymm hhi hlo
    rw [variance_centered S b O F t hS,hm]
    unfold mean moment
    have hz : (∑ i ∈ S, (F i-c)^2 * Real.exp (b i+t*O i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp [hc i hi]
    rw [hz,zero_div]

end CollatzFormal.GeneralG111

#print axioms CollatzFormal.GeneralG111.mean_mono
#print axioms CollatzFormal.GeneralG111.mean_constant
#print axioms CollatzFormal.GeneralG111.variance_about
#print axioms CollatzFormal.GeneralG111.variance_range_bound
#print axioms CollatzFormal.GeneralG111.cell_curvature_range
#print axioms CollatzFormal.GeneralG111.partition_shift
#print axioms CollatzFormal.GeneralG111.log_potential_increment
#print axioms CollatzFormal.GeneralG111.cell_variance_zero_iff
