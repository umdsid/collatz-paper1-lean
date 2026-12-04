import CollatzFormal.GeneralG107ActualEscapeResponse
import CollatzFormal.GeneralG111MergerError

open scoped BigOperators
namespace CollatzFormal.GeneralG113
open CollatzFormal.GeneralG83 CollatzFormal.GeneralG105
open CollatzFormal.GeneralG107 CollatzFormal.GeneralG111

noncomputable def tangentObservable (slope : ℝ) (i : State) : ℝ :=
  Real.log 2 * exponent i - slope * logDenominator i

/-- This is the exact finite-volume tilt in the coexistence tangent direction.
No limiting differentiability is asserted here. -/
theorem actual_tangent_partition (r : ℕ) (beta t slope s : ℝ) :
    partition (states r) (baseEnergy beta t) (tangentObservable slope) (-s) =
      CollatzFormal.GeneralG74.survivorPartition r (beta+s) (t+s*slope) := by
  rw [← actual_denominator_partition r (beta+s) (t+s*slope)]
  unfold partition moment baseEnergy tangentObservable
  apply Finset.sum_congr rfl
  intro i hi
  simp only [one_mul]
  congr 1
  ring

theorem actual_tangent_log_response (r : ℕ) (beta t slope s : ℝ) :
    HasDerivAt (fun x => Real.log
      (CollatzFormal.GeneralG74.survivorPartition (r+1) (beta-x) (t-x*slope)))
      (mean (states (r+1)) (baseEnergy beta t) (tangentObservable slope)
        (tangentObservable slope) s) s := by
  have hf : (fun x => Real.log
      (CollatzFormal.GeneralG74.survivorPartition (r+1) (beta-x) (t-x*slope))) =
      (fun x => Real.log (partition (states (r+1)) (baseEnergy beta t) (tangentObservable slope) x)) := by
    funext x
    have h := actual_tangent_partition (r+1) beta t slope (-x)
    simpa only [neg_neg, sub_eq_add_neg, neg_mul] using congrArg Real.log h.symm
  rw [hf]
  exact log_partition_response _ _ _ _ (survivor_states_nonempty r)

/-- Finite Chernoff inequality in a general Gibbs cell; the event is explicit. -/
theorem upper_tail_tilt {ι : Type*} (S : Finset ι) (b O F : ι → ℝ)
    (t q a : ℝ) (hS : S.Nonempty) (hq : 0 ≤ q) :
    mean S b O (fun i => if a ≤ F i then 1 else 0) t ≤
      Real.exp (-q*a) * mean S b O (fun i => Real.exp (q*F i)) t := by
  classical
  rw [← CollatzFormal.GeneralG106.mean_scale]
  apply mean_mono S b O _ _ t hS
  intro i hi
  by_cases h : a ≤ F i
  · rw [if_pos h, ← Real.exp_add]
    calc
      1 = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (-q*a+q*F i) :=
        Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hq (sub_nonneg.mpr h)])
  · rw [if_neg h]
    positivity

/-- Directional equality of the two branch slopes at coexistence. -/
theorem tangent_equal_endpoints (h g k : ℝ) (hg : g ≠ 0) :
    h*k - (h*(k-1)/g)*g = h := by
  rw [div_mul_cancel₀ _ hg]
  ring

/-- Joint concentration reduces to tangent concentration and endpoint concentration. -/
theorem exponent_error_from_tangent (h slope B A k a : ℝ) (hh : 0 ≤ h)
    (he : h*k-slope*a = h) :
    h * |B-k| ≤ |h*B-slope*A-h| + abs slope * abs (A-a) := by
  have hid : h*(B-k) = (h*B-slope*A-h) + slope*(A-a) := by linarith only [he]
  calc
    _ = |h*(B-k)| := by rw [abs_mul, abs_of_nonneg hh]
    _ = |(h*B-slope*A-h)+slope*(A-a)| := by rw [hid]
    _ ≤ _ := by simpa only [abs_mul] using abs_add_le (h*B-slope*A-h) (slope*(A-a))

end CollatzFormal.GeneralG113

#print axioms CollatzFormal.GeneralG113.actual_tangent_partition
#print axioms CollatzFormal.GeneralG113.actual_tangent_log_response
#print axioms CollatzFormal.GeneralG113.upper_tail_tilt
#print axioms CollatzFormal.GeneralG113.tangent_equal_endpoints
#print axioms CollatzFormal.GeneralG113.exponent_error_from_tangent
