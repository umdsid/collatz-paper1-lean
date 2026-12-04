import CollatzFormal.GeneralG83SurvivorGibbsBridge

open scoped BigOperators
namespace CollatzFormal.GeneralG84
open CollatzFormal.GeneralG74 CollatzFormal.GeneralG76 CollatzFormal.GeneralG80
open CollatzFormal.GeneralG81 CollatzFormal.GeneralG82 CollatzFormal.GeneralG83

/-- The partition bridge is now a theorem rather than a hypothesis. -/
theorem actual_projected_tail (E : ℕ → Finset State) (beta t p q a c : ℝ)
    (hgap : SurvivorGapBudget) (hb : 0 < beta) (ht : t < beta)
    (hb' : 0 < beta-p/Real.log 2) (ht' : t+q < beta-p/Real.log 2)
    (hE : ∀ r, E r ⊆ states (r+1))
    (ha : ∀ r i, i ∈ E r → ((r+1:ℕ):ℝ)*a ≤ p*exponent i+q*logDenominator i)
    (hc : 0 < c) (hm : survivorLimit (beta-p/Real.log 2) (t+q)-survivorLimit beta t-a ≤ -2*c) :
    ∃ N : ℕ, ∀ r ≥ N, gibbs (r+1) (E r) beta t ≤ Real.exp (-c*((r+1:ℕ):ℝ)) := by
  exact survivor_projected_tail_of_partition_bridge
    (fun r => states (r+1)) E (fun _ => exponent) (fun _ => logDenominator)
    beta t p q a c hgap hb ht hb' ht' survivor_states_nonempty hE ha
    (fun r b v => survivor_joint_pressure (r+1) b v) hc hm

/-- Field-only tails also apply unconditionally when both pressures converge
by the nonnegative-field theorem G79. -/
theorem actual_field_tail_positive (E : ℕ → Finset State) (beta t q a c : ℝ)
    (ht : 0 ≤ t) (htb : t < beta) (hq : 0 ≤ t+q) (hqb : t+q < beta)
    (hE : ∀ r, E r ⊆ states (r+1))
    (ha : ∀ r i, i ∈ E r → ((r+1:ℕ):ℝ)*a ≤ q*logDenominator i)
    (hc : 0 < c) (hm : q*Real.log 3-a ≤ -2*c) :
    ∃ N : ℕ, ∀ r ≥ N, gibbs (r+1) (E r) beta t ≤ Real.exp (-c*((r+1:ℕ):ℝ)) := by
  have hp := CollatzFormal.GeneralG79.survivor_positive_pressure_limit beta t ht htb
  have hq' := CollatzFormal.GeneralG79.survivor_positive_pressure_limit beta (t+q) hq hqb
  have hp' : Filter.Tendsto (fun r : ℕ => jointPressure ((r+1:ℕ):ℝ) (states (r+1)) exponent logDenominator beta t)
      Filter.atTop (nhds (survivorFluid beta 0+t*Real.log 3)) := by
    simpa only [survivor_joint_pressure] using hp
  have hq'' : Filter.Tendsto (fun r : ℕ => jointPressure ((r+1:ℕ):ℝ) (states (r+1)) exponent logDenominator
      (beta-0/Real.log 2) (t+q)) Filter.atTop (nhds (survivorFluid beta 0+(t+q)*Real.log 3)) := by
    simpa only [zero_div, sub_zero, survivor_joint_pressure] using hq'
  refine eventual_projected_tail (fun r => states (r+1)) E (fun _ => exponent) (fun _ => logDenominator)
    beta t 0 q a c _ _ survivor_states_nonempty hE ?_ hp' hq'' hc ?_
  · intro r i hi
    simpa only [zero_mul,zero_add] using ha r i hi
  · linarith only [hm]

/-- Fluid lower tail with a negative tilt staying strictly inside the fluid phase. -/
theorem fluid_denominator_lower_tail (E : ℕ → Finset State) (beta t q eps : ℝ)
    (hgap : SurvivorGapBudget) (hb : 0 < beta) (ht : t < beta)
    (hq : 0 < q) (he : 0 < eps)
    (hf : -freezingField beta ≤ t-q)
    (hE : ∀ r, E r ⊆ states (r+1))
    (ha : ∀ r i, i ∈ E r → logDenominator i ≤ ((r+1:ℕ):ℝ)*(Real.log 3-eps)) :
    ∃ N : ℕ, ∀ r ≥ N, gibbs (r+1) (E r) beta t ≤ Real.exp (-(q*eps/2)*((r+1:ℕ):ℝ)) := by
  have hf' : -freezingField beta ≤ t := by linarith
  have hi := fluid_field_increment beta t (-q) hb hf' (by linarith)
  have hc : 0 < q*eps/2 := by positivity
  refine actual_projected_tail E beta t 0 (-q) (-q*(Real.log 3-eps)) (q*eps/2)
    hgap hb ht ?_ ?_ hE ?_ hc ?_
  · simpa using hb
  · simp only [zero_div,sub_zero]; linarith
  · intro r i hi'
    simp only [zero_mul,zero_add]
    have hh := mul_le_mul_of_nonpos_left (ha r i hi') (show -q ≤ 0 by linarith)
    nlinarith only [hh]
  · simp only [zero_div,sub_zero]
    nlinarith only [hi]

/-- Frozen upper tail with a positive tilt staying in the frozen phase. -/
theorem frozen_denominator_upper_tail (E : ℕ → Finset State) (beta t q eps : ℝ)
    (hgap : SurvivorGapBudget) (hb : 0 < beta) (ht : t < beta)
    (hq : 0 < q) (he : 0 < eps)
    (hf : t+q ≤ -freezingField beta) (ht' : t+q < beta)
    (hE : ∀ r, E r ⊆ states (r+1))
    (ha : ∀ r i, i ∈ E r → ((r+1:ℕ):ℝ)*eps ≤ logDenominator i) :
    ∃ N : ℕ, ∀ r ≥ N, gibbs (r+1) (E r) beta t ≤ Real.exp (-(q*eps/2)*((r+1:ℕ):ℝ)) := by
  have hi := frozen_field_increment beta t q hb (by linarith) hf
  refine actual_projected_tail E beta t 0 q (q*eps) (q*eps/2)
    hgap hb ht ?_ ?_ hE ?_ (by positivity) ?_
  · simpa using hb
  · simpa using ht'
  · intro r i hi'
    simp only [zero_mul,zero_add]
    have hh := mul_le_mul_of_nonneg_left (ha r i hi') hq.le
    nlinarith only [hh]
  · simp only [zero_div,sub_zero]
    nlinarith only [hi]

end CollatzFormal.GeneralG84

#print axioms CollatzFormal.GeneralG84.actual_projected_tail
#print axioms CollatzFormal.GeneralG84.actual_field_tail_positive
#print axioms CollatzFormal.GeneralG84.fluid_denominator_lower_tail
#print axioms CollatzFormal.GeneralG84.frozen_denominator_upper_tail
