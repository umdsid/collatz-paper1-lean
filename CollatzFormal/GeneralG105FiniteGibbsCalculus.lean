import CollatzFormal.GeneralG104EscapeThermodynamics
import Mathlib

open scoped BigOperators
namespace CollatzFormal.GeneralG105

variable {ι : Type*}

noncomputable def moment (S : Finset ι) (b O F : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ S, F i * Real.exp (b i + t * O i)

noncomputable def partition (S : Finset ι) (b O : ι → ℝ) (t : ℝ) : ℝ :=
  moment S b O (fun _ => 1) t

noncomputable def mean (S : Finset ι) (b O F : ι → ℝ) (t : ℝ) : ℝ :=
  moment S b O F t / partition S b O t

 theorem moment_derivative (S : Finset ι) (b O F : ι → ℝ) (t : ℝ) :
    HasDerivAt (moment S b O F) (moment S b O (fun i => F i * O i) t) t := by
  classical
  unfold moment
  induction S using Finset.induction_on with
  | empty => simpa using (hasDerivAt_const t (0 : ℝ))
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    have hlin : HasDerivAt (fun x : ℝ => b i + x * O i) (O i) t := by
      simpa using ((hasDerivAt_id t).mul_const (O i)).const_add (b i)
    have hex := hlin.exp
    have hh := hex.const_mul (F i)
    convert hh.add ih using 1 <;> ring

 theorem partition_pos (S : Finset ι) (b O : ι → ℝ) (t : ℝ) (hS : S.Nonempty) :
    0 < partition S b O t := by
  unfold partition moment
  simp only [one_mul]
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) hS

 theorem partition_derivative (S : Finset ι) (b O : ι → ℝ) (t : ℝ) :
    HasDerivAt (partition S b O) (moment S b O O t) t := by
  unfold partition
  simpa only [one_mul] using moment_derivative S b O (fun _ => 1) t

 theorem mean_one (S : Finset ι) (b O : ι → ℝ) (t : ℝ) (hS : S.Nonempty) :
    mean S b O (fun _ => 1) t = 1 := by
  unfold mean
  change partition S b O t / partition S b O t = 1
  exact div_self (partition_pos S b O t hS).ne'

 theorem fluctuation_response (S : Finset ι) (b O F : ι → ℝ) (t : ℝ) (hS : S.Nonempty) :
    HasDerivAt (mean S b O F)
      (mean S b O (fun i => F i * O i) t - mean S b O F t * mean S b O O t) t := by
  have hp := (partition_pos S b O t hS).ne'
  have hd := (moment_derivative S b O F t).div (partition_derivative S b O t) hp
  have hfun : mean S b O F = moment S b O F / partition S b O := rfl
  have hscalar :
      mean S b O (fun i => F i * O i) t - mean S b O F t * mean S b O O t =
        (moment S b O (fun i => F i * O i) t * partition S b O t -
          moment S b O F t * moment S b O O t) / partition S b O t ^ 2 := by
    unfold mean
    field_simp [hp] <;> ring
  rw [hscalar, hfun]
  exact hd

 theorem log_partition_response (S : Finset ι) (b O : ι → ℝ) (t : ℝ) (hS : S.Nonempty) :
    HasDerivAt (fun x => Real.log (partition S b O x)) (mean S b O O t) t := by
  exact (partition_derivative S b O t).log (partition_pos S b O t hS).ne'

end CollatzFormal.GeneralG105

#print axioms CollatzFormal.GeneralG105.moment_derivative
#print axioms CollatzFormal.GeneralG105.partition_pos
#print axioms CollatzFormal.GeneralG105.partition_derivative
#print axioms CollatzFormal.GeneralG105.mean_one
#print axioms CollatzFormal.GeneralG105.fluctuation_response
#print axioms CollatzFormal.GeneralG105.log_partition_response
