import CollatzFormal.GeneralG91SurvivorPhasePartitions

namespace CollatzFormal.GeneralG92
open CollatzFormal.GeneralG80 CollatzFormal.GeneralG81 CollatzFormal.GeneralG83
open CollatzFormal.GeneralG84 CollatzFormal.GeneralG91

/-- Event probabilities bounded by exp(-cR) are eventually below 1/4. -/
theorem eventual_quarter (c : ℝ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ r ≥ N, Real.exp (-c*((r+1:ℕ):ℝ)) < 1/4 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.log 4/c)
  refine ⟨N,?_⟩
  intro r hr
  have hcast : (N:ℝ) ≤ ((r+1:ℕ):ℝ) := by exact_mod_cast (hr.trans (Nat.le_succ r))
  have h := (div_lt_iff₀ hc).mp (hN.trans_le hcast)
  have h' : -c*((r+1:ℕ):ℝ) < -Real.log 4 := by linarith
  calc
    _ < Real.exp (-Real.log 4) := Real.exp_lt_exp.mpr h'
    _ = 1/4 := by rw [Real.exp_neg,Real.exp_log (by norm_num : 0 < (4:ℝ))] <;> norm_num

/-- Actual low phase dominates strictly at a fixed field left of coexistence. -/
theorem frozen_phase_bracket (beta eps delta : ℝ) (hgap : SurvivorGapBudget)
    (hb : 0 < beta) (he : 0 < eps) (hd : 0 < delta) (hcut : 2*eps ≤ Real.log 3) :
    ∃ N : ℕ, ∀ r ≥ N,
      gibbs (r+1) (highStates (r+1) eps) beta (-freezingField beta-delta) <
      gibbs (r+1) (lowStates (r+1) eps) beta (-freezingField beta-delta) := by
  let t := -freezingField beta-delta
  let E := fun r : ℕ => otherStates (r+1) (lowStates (r+1) eps)
  have hq : 0 < delta/2 := by linarith
  have hf := freezingField_nonnegative beta hb
  have ht : t < beta := by dsimp [t]; linarith
  have ht' : t+delta/2 < beta := by dsimp [t]; linarith
  have hEs : ∀ r, E r ⊆ states (r+1) := by
    intro r i hi
    exact ((other_mem _ _ _).mp hi).1
  have hE : ∀ r i, i ∈ E r → ((r+1:ℕ):ℝ)*eps ≤ logDenominator i := by
    intro r i hi
    obtain ⟨hs,hn⟩ := (other_mem _ _ _).mp hi
    exact le_of_not_gt (fun hh => hn ((low_mem _ _ _).mpr ⟨hs,hh⟩))
  obtain ⟨N,hN⟩ := frozen_denominator_upper_tail E beta t (delta/2) eps hgap hb ht hq he
    (by dsimp [t]; linarith) ht' hEs hE
  obtain ⟨M,hM⟩ := eventual_quarter (delta/2*eps/2) (by positivity)
  refine ⟨max N M,?_⟩
  intro r hr
  have hsmall := (hN r ((le_max_left _ _).trans hr)).trans_lt (hM r ((le_max_right _ _).trans hr))
  have hlo : lowStates (r+1) eps ⊆ states (r+1) := fun i hi => ((low_mem _ _ _).mp hi).1
  have hcomp := complement_mass r _ beta t hlo
  have hhE : highStates (r+1) eps ⊆ E r := by
    intro i hi
    obtain ⟨hs,hh⟩ := (high_mem _ _ _).mp hi
    apply (other_mem _ _ _).mpr
    refine ⟨hs,?_⟩
    intro hl
    have hc := ((low_mem _ _ _).mp hl).2
    have hh' : ((r+1:ℕ):ℝ)*eps ≤ ((r+1:ℕ):ℝ)*(Real.log 3-eps) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hmono := gibbs_mono (r+1) _ _ beta t hhE
  change gibbs (r+1) (highStates (r+1) eps) beta t < gibbs (r+1) (lowStates (r+1) eps) beta t
  change gibbs (r+1) (lowStates (r+1) eps) beta t + gibbs (r+1) (E r) beta t = 1 at hcomp
  linarith only [hsmall,hcomp,hmono]

/-- Actual high phase dominates strictly at a fixed field right of coexistence. -/
theorem fluid_phase_bracket (beta eps delta : ℝ) (hgap : SurvivorGapBudget)
    (hb : 0 < beta) (he : 0 < eps) (hd : 0 < delta) (hcut : 2*eps ≤ Real.log 3)
    (ht : -freezingField beta+delta < beta) :
    ∃ N : ℕ, ∀ r ≥ N,
      gibbs (r+1) (lowStates (r+1) eps) beta (-freezingField beta+delta) <
      gibbs (r+1) (highStates (r+1) eps) beta (-freezingField beta+delta) := by
  let t := -freezingField beta+delta
  let E := fun r : ℕ => otherStates (r+1) (highStates (r+1) eps)
  have hq : 0 < delta/2 := by linarith
  have hEs : ∀ r, E r ⊆ states (r+1) := by
    intro r i hi
    exact ((other_mem _ _ _).mp hi).1
  have hE : ∀ r i, i ∈ E r → logDenominator i ≤ ((r+1:ℕ):ℝ)*(Real.log 3-eps) := by
    intro r i hi
    obtain ⟨hs,hn⟩ := (other_mem _ _ _).mp hi
    exact le_of_not_gt (fun hh => hn ((high_mem _ _ _).mpr ⟨hs,hh⟩))
  obtain ⟨N,hN⟩ := fluid_denominator_lower_tail E beta t (delta/2) eps hgap hb ht hq he
    (by dsimp [t]; linarith) hEs hE
  obtain ⟨M,hM⟩ := eventual_quarter (delta/2*eps/2) (by positivity)
  refine ⟨max N M,?_⟩
  intro r hr
  have hsmall := (hN r ((le_max_left _ _).trans hr)).trans_lt (hM r ((le_max_right _ _).trans hr))
  have hhi : highStates (r+1) eps ⊆ states (r+1) := fun i hi => ((high_mem _ _ _).mp hi).1
  have hcomp := complement_mass r _ beta t hhi
  have hlE : lowStates (r+1) eps ⊆ E r := by
    intro i hi
    obtain ⟨hs,hh⟩ := (low_mem _ _ _).mp hi
    apply (other_mem _ _ _).mpr
    refine ⟨hs,?_⟩
    intro hl
    have hc := ((high_mem _ _ _).mp hl).2
    have hh' : ((r+1:ℕ):ℝ)*eps ≤ ((r+1:ℕ):ℝ)*(Real.log 3-eps) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hmono := gibbs_mono (r+1) _ _ beta t hlE
  change gibbs (r+1) (lowStates (r+1) eps) beta t < gibbs (r+1) (highStates (r+1) eps) beta t
  change gibbs (r+1) (highStates (r+1) eps) beta t + gibbs (r+1) (E r) beta t = 1 at hcomp
  linarith only [hsmall,hcomp,hmono]

end CollatzFormal.GeneralG92

#print axioms CollatzFormal.GeneralG92.eventual_quarter
#print axioms CollatzFormal.GeneralG92.frozen_phase_bracket
#print axioms CollatzFormal.GeneralG92.fluid_phase_bracket
