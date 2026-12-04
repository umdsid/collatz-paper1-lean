import CollatzFormal.GeneralG93SurvivorBalancedField

open scoped BigOperators
namespace CollatzFormal.GeneralG94
open CollatzFormal.GeneralG80 CollatzFormal.GeneralG81 CollatzFormal.GeneralG82
open CollatzFormal.GeneralG83 CollatzFormal.GeneralG90 CollatzFormal.GeneralG91
open CollatzFormal.GeneralG93

/-- Nonasymptotic tilt comparison on every event of the actual ensemble. -/
theorem phaseZ_shift_bounds (r : ℕ) (E : Finset State) (beta t q : ℝ)
    (hE : E ⊆ states (r+1)) :
    Real.exp (-(abs q) * (((r+1:ℕ):ℝ)*Real.log 3))*phaseZ E beta t ≤ phaseZ E beta (t+q) ∧
    phaseZ E beta (t+q) ≤ Real.exp ((abs q) * (((r+1:ℕ):ℝ)*Real.log 3))*phaseZ E beta t := by
  let B := ((r+1:ℕ):ℝ)*Real.log 3
  have hD : ∀ i ∈ E, -(abs q) * B ≤ q*logDenominator i ∧ q*logDenominator i ≤ (abs q) * B := by
    intro i hi
    obtain ⟨ha,hb⟩ := state_log_bounds r i (hE hi)
    change logDenominator i ≤ B at hb
    constructor
    · exact (mul_le_mul_of_nonpos_left hb (neg_nonpos.mpr (abs_nonneg q))).trans
        (mul_le_mul_of_nonneg_right (neg_abs_le q) ha)
    · exact (mul_le_mul_of_nonneg_right (le_abs_self q) ha).trans
        (mul_le_mul_of_nonneg_left hb (abs_nonneg q))
  constructor
  · change Real.exp (-(abs q) * B)*phaseZ E beta t ≤ phaseZ E beta (t+q)
    unfold phaseZ jointPartition
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [(hD i hi).1]
  · change phaseZ E beta (t+q) ≤ Real.exp ((abs q) * B)*phaseZ E beta t
    unfold phaseZ jointPartition
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [(hD i hi).2]

/-- Change-of-measure loss is at most twice the maximal extensive field shift. -/
theorem gibbs_shift_upper (r : ℕ) (E : Finset State) (beta t q : ℝ)
    (hE : E ⊆ states (r+1)) :
    gibbs (r+1) E beta (t+q) ≤
      Real.exp (2 * (abs q) * (((r+1:ℕ):ℝ)*Real.log 3))*gibbs (r+1) E beta t := by
  let C := (abs q) * (((r+1:ℕ):ℝ)*Real.log 3)
  let Z := phaseZ (states (r+1)) beta t
  let Z' := phaseZ (states (r+1)) beta (t+q)
  let A := phaseZ E beta t
  let A' := phaseZ E beta (t+q)
  have hZ : 0 < Z := jointPartition_pos _ _ _ _ _ (survivor_states_nonempty r)
  have hZ' : 0 < Z' := jointPartition_pos _ _ _ _ _ (survivor_states_nonempty r)
  have hA : 0 ≤ A := phaseZ_nonneg E beta t
  have h1 : A' ≤ Real.exp C*A := (phaseZ_shift_bounds r E beta t q hE).2
  have h2 : Real.exp (-C)*Z ≤ Z' := by
    simpa only [C, neg_mul] using
      (phaseZ_shift_bounds r (states (r+1)) beta t q (fun _ h => h)).1
  have h3 : Z ≤ Real.exp C*Z' := by
    calc
      Z = Real.exp C*(Real.exp (-C)*Z) := by rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)
  have hp : A'*Z ≤ (Real.exp C*A)*(Real.exp C*Z') :=
    mul_le_mul h1 h3 hZ.le (mul_nonneg (Real.exp_nonneg _) hA)
  have hh : A'/Z' ≤ Real.exp (C+C)*(A/Z) := by
    apply (div_le_iff₀ hZ').2
    have he : (Real.exp (C+C)*(A/Z))*Z' = (Real.exp (C+C)*A*Z')/Z := by ring
    rw [he]
    apply (le_div_iff₀ hZ).2
    calc
      _ ≤ (Real.exp C*A)*(Real.exp C*Z') := hp
      _ = _ := by rw [Real.exp_add]; ring
  change A'/Z' ≤ Real.exp (2 * (abs q) * (((r+1:ℕ):ℝ)*Real.log 3))*(A/Z)
  have he : 2 * (abs q) * (((r+1:ℕ):ℝ)*Real.log 3) = C+C := by dsimp [C]; ring
  rw [he]
  exact hh

/-- Intermediate states stay exponentially suppressed throughout a fixed small
neighborhood of the critical field, uniformly in the field. -/
theorem uniform_moving_suppression (beta eps : ℝ) (hgap : SurvivorGapBudget)
    (hb : 0 < beta) (he : 0 < eps) :
    ∃ c delta : ℝ, 0 < c ∧ 0 < delta ∧ ∃ N : ℕ, ∀ r ≥ N, ∀ q : ℝ,
      (abs q) ≤ delta → gibbs (r+1) (interiorStates (r+1) eps) beta (-freezingField beta+q) ≤
        Real.exp (-c*((r+1:ℕ):ℝ)) := by
  obtain ⟨c,hc,N,hN⟩ := actual_coexistence_suppression beta eps hgap hb he
  have hg : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨c/2,c/(4*Real.log 3),by positivity,by positivity,N,?_⟩
  intro r hr q hq
  have hE : interiorStates (r+1) eps ⊆ states (r+1) := fun i hi => ((interiorStates_mem _ _ _).mp hi).1
  have hq' := (le_div_iff₀ (show 0 < 4*Real.log 3 by positivity)).mp hq
  have hR : 0 ≤ ((r+1:ℕ):ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hq' hR
  calc
    _ ≤ Real.exp (2 * (abs q) * (((r+1:ℕ):ℝ)*Real.log 3))*
        gibbs (r+1) (interiorStates (r+1) eps) beta (-freezingField beta) := gibbs_shift_upper r _ beta _ q hE
    _ ≤ Real.exp (2 * (abs q) * (((r+1:ℕ):ℝ)*Real.log 3))*Real.exp (-c*((r+1:ℕ):ℝ)) :=
      mul_le_mul_of_nonneg_left (hN r hr) (Real.exp_nonneg _)
    _ ≤ Real.exp (-(c/2)*((r+1:ℕ):ℝ)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [hmul]

/-- At a balanced finite-volume field the endpoint probabilities both differ
from one half by exactly half the intermediate-event probability. -/
theorem balanced_half_mass (r : ℕ) (eps beta t : ℝ) (he : 2*eps ≤ Real.log 3)
    (hz : balance (r+1) eps beta t = 0) :
    gibbs (r+1) (lowStates (r+1) eps) beta t =
      (1-gibbs (r+1) (interiorStates (r+1) eps) beta t)/2 ∧
    gibbs (r+1) (highStates (r+1) eps) beta t =
      (1-gibbs (r+1) (interiorStates (r+1) eps) beta t)/2 := by
  have h := balance_zero_eq (r+1) eps beta t hz
  have hp := phase_mass_decomp r eps beta t he
  constructor <;> linarith only [h,hp]

/-- Actual two-phase coexistence at moving equal-weight fields arbitrarily
close to the thermodynamic critical field, with exponential mass error. -/
theorem actual_balanced_coexistence (beta eps rho : ℝ) (hgap : SurvivorGapBudget)
    (hb : 0 < beta) (he : 0 < eps) (hcut : 2*eps ≤ Real.log 3) (hrho : 0 < rho) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ r ≥ N, ∃ t : ℝ,
      |t+freezingField beta| ≤ rho ∧ balance (r+1) eps beta t = 0 ∧
      gibbs (r+1) (interiorStates (r+1) eps) beta t ≤ Real.exp (-c*((r+1:ℕ):ℝ)) ∧
      |gibbs (r+1) (lowStates (r+1) eps) beta t-1/2| ≤ Real.exp (-c*((r+1:ℕ):ℝ))/2 ∧
      |gibbs (r+1) (highStates (r+1) eps) beta t-1/2| ≤ Real.exp (-c*((r+1:ℕ):ℝ))/2 := by
  obtain ⟨c,d,hc,hd,N,hN⟩ := uniform_moving_suppression beta eps hgap hb he
  let delta := min rho (min d (beta/2))
  have hdelta : 0 < delta := by
    dsimp [delta]
    exact lt_min hrho (lt_min hd (by positivity))
  have hdrho : delta ≤ rho := min_le_left _ _
  have hdd : delta ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hdb : delta ≤ beta/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hf := freezingField_nonnegative beta hb
  obtain ⟨M,hM⟩ := actual_balanced_field_bracket beta eps delta hgap hb he hdelta hcut (by linarith)
  refine ⟨c,hc,max N M,?_⟩
  intro r hr
  obtain ⟨t,ht,hz⟩ := hM r ((le_max_right _ _).trans hr)
  have hq : |t+freezingField beta| ≤ delta := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hmid := hN r ((le_max_left _ _).trans hr) (t+freezingField beta) (hq.trans hdd)
  have hfield : -freezingField beta+(t+freezingField beta) = t := by ring
  rw [hfield] at hmid
  have hnon := gibbs_nonneg (r+1) (interiorStates (r+1) eps) beta t
  obtain ⟨hlo,hhi⟩ := balanced_half_mass r eps beta t hcut hz
  refine ⟨t,hq.trans hdrho,hz,hmid,?_,?_⟩
  · rw [hlo]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [hhi]
    exact abs_le.mpr ⟨by linarith,by linarith⟩

end CollatzFormal.GeneralG94

#print axioms CollatzFormal.GeneralG94.phaseZ_shift_bounds
#print axioms CollatzFormal.GeneralG94.gibbs_shift_upper
#print axioms CollatzFormal.GeneralG94.uniform_moving_suppression
#print axioms CollatzFormal.GeneralG94.balanced_half_mass
#print axioms CollatzFormal.GeneralG94.actual_balanced_coexistence
