import CollatzFormal.GeneralG92SurvivorPhaseBrackets
import Mathlib.Topology.Order.IntermediateValue

open scoped BigOperators
namespace CollatzFormal.GeneralG93
open CollatzFormal.GeneralG80 CollatzFormal.GeneralG81 CollatzFormal.GeneralG82
open CollatzFormal.GeneralG83 CollatzFormal.GeneralG91 CollatzFormal.GeneralG92

noncomputable def balance (r : ℕ) (eps beta t : ℝ) : ℝ :=
  phaseZ (highStates r eps) beta t - phaseZ (lowStates r eps) beta t

theorem phaseZ_continuous (E : Finset State) (beta : ℝ) : Continuous (phaseZ E beta) := by
  unfold phaseZ jointPartition
  first | fun_prop | (apply continuous_finset_sum; intro i hi; fun_prop)

theorem balance_continuous (r : ℕ) (eps beta : ℝ) : Continuous (balance r eps beta) := by
  unfold balance
  exact (phaseZ_continuous _ _).sub (phaseZ_continuous _ _)

theorem balance_zero_eq (r : ℕ) (eps beta t : ℝ) (hz : balance r eps beta t = 0) :
    gibbs r (lowStates r eps) beta t = gibbs r (highStates r eps) beta t := by
  unfold balance at hz
  unfold gibbs
  change phaseZ (lowStates r eps) beta t / phaseZ (states r) beta t =
    phaseZ (highStates r eps) beta t / phaseZ (states r) beta t
  rw [show phaseZ (lowStates r eps) beta t = phaseZ (highStates r eps) beta t by linarith]

/-- Every fixed sufficiently small neighborhood of coexistence eventually contains
an actual equal-restricted-mass field. No assumed finite-size correction. -/
theorem actual_balanced_field_bracket (beta eps delta : ℝ) (hgap : SurvivorGapBudget)
    (hb : 0 < beta) (he : 0 < eps) (hd : 0 < delta) (hcut : 2*eps ≤ Real.log 3)
    (ht : -freezingField beta+delta < beta) :
    ∃ N : ℕ, ∀ r ≥ N, ∃ t : ℝ,
      t ∈ Set.Icc (-freezingField beta-delta) (-freezingField beta+delta) ∧
      balance (r+1) eps beta t = 0 := by
  obtain ⟨N,hN⟩ := frozen_phase_bracket beta eps delta hgap hb he hd hcut
  obtain ⟨M,hM⟩ := fluid_phase_bracket beta eps delta hgap hb he hd hcut ht
  refine ⟨max N M,?_⟩
  intro r hr
  have hleft := hN r ((le_max_left _ _).trans hr)
  have hright := hM r ((le_max_right _ _).trans hr)
  unfold gibbs at hleft hright
  have hpl := jointPartition_pos (states (r+1)) exponent logDenominator beta (-freezingField beta-delta) (survivor_states_nonempty r)
  have hpr := jointPartition_pos (states (r+1)) exponent logDenominator beta (-freezingField beta+delta) (survivor_states_nonempty r)
  have hl := (div_lt_div_iff_of_pos_right hpl).mp hleft
  have hh := (div_lt_div_iff_of_pos_right hpr).mp hright
  have ha : balance (r+1) eps beta (-freezingField beta-delta) ≤ 0 := by
    unfold balance phaseZ
    linarith only [hl]
  have hz : 0 ≤ balance (r+1) eps beta (-freezingField beta+delta) := by
    unfold balance phaseZ
    linarith only [hh]
  have hv := intermediate_value_Icc (show -freezingField beta-delta ≤ -freezingField beta+delta by linarith)
    (balance_continuous (r+1) eps beta).continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨ha,hz⟩)
  obtain ⟨t,htm,htz⟩ := hv
  exact ⟨t,htm,htz⟩

end CollatzFormal.GeneralG93

#print axioms CollatzFormal.GeneralG93.phaseZ_continuous
#print axioms CollatzFormal.GeneralG93.balance_continuous
#print axioms CollatzFormal.GeneralG93.balance_zero_eq
#print axioms CollatzFormal.GeneralG93.actual_balanced_field_bracket
