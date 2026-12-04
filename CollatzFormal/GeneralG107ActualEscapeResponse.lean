import CollatzFormal.GeneralG106Susceptibility

open scoped BigOperators
namespace CollatzFormal.GeneralG107
open CollatzFormal.GeneralG83 CollatzFormal.GeneralG104
open CollatzFormal.GeneralG105 CollatzFormal.GeneralG106

noncomputable def baseEnergy (beta t : ℝ) (i : State) : ℝ :=
  -beta * exponent i * Real.log 2 + t * logDenominator i

 theorem actual_escape_moment_partition (r : ℕ) (beta t eta : ℝ) :
    partition (states r) (baseEnergy beta t) escapeObservable eta =
      CollatzFormal.GeneralG74.survivorPartition r (beta-eta) (t-eta) := by
  rw [← actual_escape_partition_shift r beta t eta]
  unfold partition moment baseEnergy escapePartition
  simp only [one_mul]

 theorem actual_denominator_partition (r : ℕ) (beta t : ℝ) :
    partition (states r) (baseEnergy beta 0) logDenominator t =
      CollatzFormal.GeneralG74.survivorPartition r beta t := by
  rw [← survivor_joint_partition r beta t]
  unfold partition moment baseEnergy CollatzFormal.GeneralG82.jointPartition
  simp only [one_mul, zero_mul, add_zero]

 theorem escape_log_response (r : ℕ) (beta t eta : ℝ) :
    HasDerivAt (fun x => Real.log (CollatzFormal.GeneralG74.survivorPartition (r+1) (beta-x) (t-x)))
      (mean (states (r+1)) (baseEnergy beta t) escapeObservable escapeObservable eta) eta := by
  have he : (fun x => Real.log (CollatzFormal.GeneralG74.survivorPartition (r+1) (beta-x) (t-x))) =
      (fun x => Real.log (partition (states (r+1)) (baseEnergy beta t) escapeObservable x)) := by
    funext x
    rw [actual_escape_moment_partition]
  rw [he]
  exact log_partition_response _ _ _ _ (survivor_states_nonempty r)

 theorem actual_escape_susceptibility (r : ℕ) (beta t eta : ℝ) :
    HasDerivAt (mean (states (r+1)) (baseEnergy beta t) escapeObservable escapeObservable)
      (variance (states (r+1)) (baseEnergy beta t) escapeObservable escapeObservable eta) eta := by
  exact susceptibility _ _ _ _ (survivor_states_nonempty r)

 theorem actual_denominator_susceptibility (r : ℕ) (beta t : ℝ) :
    HasDerivAt (mean (states (r+1)) (baseEnergy beta 0) logDenominator logDenominator)
      (variance (states (r+1)) (baseEnergy beta 0) logDenominator logDenominator t) t := by
  exact susceptibility _ _ _ _ (survivor_states_nonempty r)

 theorem actual_escape_stability (r : ℕ) (beta t eta : ℝ) :
    0 ≤ variance (states (r+1)) (baseEnergy beta t) escapeObservable escapeObservable eta := by
  exact variance_nonneg _ _ _ _ _ (survivor_states_nonempty r)

end CollatzFormal.GeneralG107

#print axioms CollatzFormal.GeneralG107.actual_escape_moment_partition
#print axioms CollatzFormal.GeneralG107.actual_denominator_partition
#print axioms CollatzFormal.GeneralG107.escape_log_response
#print axioms CollatzFormal.GeneralG107.actual_escape_susceptibility
#print axioms CollatzFormal.GeneralG107.actual_denominator_susceptibility
#print axioms CollatzFormal.GeneralG107.actual_escape_stability
