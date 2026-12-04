import CollatzFormal.GeneralG105FiniteGibbsCalculus

open scoped BigOperators
namespace CollatzFormal.GeneralG106
open CollatzFormal.GeneralG105
variable {ι : Type*}

noncomputable def covariance (S : Finset ι) (b O F G : ι → ℝ) (t : ℝ) : ℝ :=
  mean S b O (fun i => F i * G i) t - mean S b O F t * mean S b O G t

noncomputable def variance (S : Finset ι) (b O F : ι → ℝ) (t : ℝ) : ℝ :=
  covariance S b O F F t

 theorem mean_nonneg (S : Finset ι) (b O F : ι → ℝ) (t : ℝ) (hS : S.Nonempty)
    (hF : ∀ i ∈ S, 0 ≤ F i) : 0 ≤ mean S b O F t := by
  unfold mean moment
  exact div_nonneg (Finset.sum_nonneg (fun i hi => mul_nonneg (hF i hi) (Real.exp_nonneg _)))
    (partition_pos S b O t hS).le

 theorem mean_add (S : Finset ι) (b O F G : ι → ℝ) (t : ℝ) :
    mean S b O (fun i => F i + G i) t = mean S b O F t + mean S b O G t := by
  unfold mean moment
  simp only [add_mul, Finset.sum_add_distrib, add_div]

 theorem mean_scale (S : Finset ι) (b O F : ι → ℝ) (t c : ℝ) :
    mean S b O (fun i => c * F i) t = c * mean S b O F t := by
  unfold mean moment
  simp only [mul_assoc, ← Finset.mul_sum, mul_div_assoc]

 theorem covariance_symm (S : Finset ι) (b O F G : ι → ℝ) (t : ℝ) :
    covariance S b O F G t = covariance S b O G F t := by
  unfold covariance
  simp only [mul_comm]

 theorem variance_centered (S : Finset ι) (b O F : ι → ℝ) (t : ℝ) (hS : S.Nonempty) :
    variance S b O F t = mean S b O (fun i => (F i - mean S b O F t)^2) t := by
  let m := mean S b O F t
  have he : (fun i => (F i - m)^2) = (fun i => F i * F i + ((-2*m)*F i + m^2 * 1)) := by
    funext i
    ring
  change mean S b O (fun i => F i * F i) t - m*m = mean S b O (fun i => (F i-m)^2) t
  rw [he]
  simp only [mean_add, mean_scale, mean_one S b O t hS]
  ring

 theorem variance_nonneg (S : Finset ι) (b O F : ι → ℝ) (t : ℝ) (hS : S.Nonempty) :
    0 ≤ variance S b O F t := by
  rw [variance_centered S b O F t hS]
  exact mean_nonneg S b O _ t hS (fun i _ => sq_nonneg _)

 theorem susceptibility (S : Finset ι) (b O : ι → ℝ) (t : ℝ) (hS : S.Nonempty) :
    HasDerivAt (mean S b O O) (variance S b O O t) t := by
  exact fluctuation_response S b O O t hS

end CollatzFormal.GeneralG106

#print axioms CollatzFormal.GeneralG106.mean_nonneg
#print axioms CollatzFormal.GeneralG106.mean_add
#print axioms CollatzFormal.GeneralG106.mean_scale
#print axioms CollatzFormal.GeneralG106.covariance_symm
#print axioms CollatzFormal.GeneralG106.variance_centered
#print axioms CollatzFormal.GeneralG106.variance_nonneg
#print axioms CollatzFormal.GeneralG106.susceptibility
