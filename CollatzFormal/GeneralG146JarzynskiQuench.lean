import CollatzFormal.GeneralG83SurvivorGibbsBridge
import Mathlib
open scoped BigOperators
namespace CollatzFormal.GeneralG146
variable {ι : Type*}
noncomputable def Z (S : Finset ι) (H : ι → ℝ) (β : ℝ) : ℝ :=
  ∑ i ∈ S, Real.exp (-β * H i)

theorem Z_pos (S : Finset ι) (H : ι → ℝ) (β : ℝ) (hs : S.Nonempty) :
    0 < Z S H β := by
  unfold Z
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) hs

theorem exponential_quench (β H J : ℝ) :
    Real.exp (-β * H) * Real.exp (-β * (J-H)) = Real.exp (-β * J) := by
  rw [← Real.exp_add]
  congr 1
  ring

theorem jarzynski_quench (S : Finset ι) (H J : ι → ℝ) (β : ℝ) (hs : S.Nonempty) :
    (∑ i ∈ S, (Real.exp (-β * H i) / Z S H β) *
      Real.exp (-β * (J i-H i))) = Z S J β / Z S H β := by
  change (∑ i ∈ S, (Real.exp (-β * H i) / Z S H β) *
      Real.exp (-β * (J i-H i))) = (∑ i ∈ S, Real.exp (-β * J i)) / Z S H β
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  calc
    _ = (Real.exp (-β * H i) * Real.exp (-β * (J i-H i))) / (Z S H β) := by ring
    _ = _ := by rw [exponential_quench]
theorem actual_survivor_quench (r : ℕ) (β t u : ℝ) :
    (∑ i ∈ CollatzFormal.GeneralG83.states r,
      (Real.exp (-β * CollatzFormal.GeneralG83.exponent i * Real.log 2 +
        t * CollatzFormal.GeneralG83.logDenominator i) *
        Real.exp ((u-t)*CollatzFormal.GeneralG83.logDenominator i))) /
      CollatzFormal.GeneralG74.survivorPartition r β t =
      CollatzFormal.GeneralG74.survivorPartition r β u /
        CollatzFormal.GeneralG74.survivorPartition r β t := by
  congr 1
  rw [← CollatzFormal.GeneralG83.survivor_joint_partition]
  unfold CollatzFormal.GeneralG82.jointPartition
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Real.exp_add]
  congr 1
  ring
end CollatzFormal.GeneralG146
#print axioms CollatzFormal.GeneralG146.Z_pos
#print axioms CollatzFormal.GeneralG146.exponential_quench
#print axioms CollatzFormal.GeneralG146.jarzynski_quench
#print axioms CollatzFormal.GeneralG146.actual_survivor_quench
