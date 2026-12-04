import CollatzFormal.GeneralG94SurvivorMovingCoexistence

open scoped BigOperators
namespace CollatzFormal.GeneralG95
open CollatzFormal.GeneralG82 CollatzFormal.GeneralG83 CollatzFormal.GeneralG91
open CollatzFormal.GeneralG93

/-- Tilt comparison with phase-specific bounds, not a mean-field approximation. -/
theorem restricted_tilt (E : Finset State) (beta t q L U : ℝ)
    (hq : 0 ≤ q) (hD : ∀ i ∈ E, L ≤ logDenominator i ∧ logDenominator i ≤ U) :
    Real.exp (q*L)*phaseZ E beta t ≤ phaseZ E beta (t+q) ∧
    phaseZ E beta (t+q) ≤ Real.exp (q*U)*phaseZ E beta t := by
  constructor
  · unfold phaseZ jointPartition
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (hD i hi).1 hq
    nlinarith only [h]
  · unfold phaseZ jointPartition
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (hD i hi).2 hq
    nlinarith only [h]

theorem low_tilt (r : ℕ) (eps beta t q : ℝ) (hq : 0 ≤ q) :
    phaseZ (lowStates (r+1) eps) beta t ≤ phaseZ (lowStates (r+1) eps) beta (t+q) ∧
    phaseZ (lowStates (r+1) eps) beta (t+q) ≤
      Real.exp (q*(((r+1:ℕ):ℝ)*eps))*phaseZ (lowStates (r+1) eps) beta t := by
  have h := restricted_tilt (lowStates (r+1) eps) beta t q 0 (((r+1:ℕ):ℝ)*eps) hq (by
    intro i hi
    have hm := (low_mem _ _ _).mp hi
    exact ⟨(state_log_bounds r i hm.1).1,hm.2.le⟩)
  simpa only [mul_zero,Real.exp_zero,one_mul] using h

theorem high_tilt (r : ℕ) (eps beta t q : ℝ) (hq : 0 ≤ q) :
    Real.exp (q*(((r+1:ℕ):ℝ)*(Real.log 3-eps)))*phaseZ (highStates (r+1) eps) beta t ≤
      phaseZ (highStates (r+1) eps) beta (t+q) ∧
    phaseZ (highStates (r+1) eps) beta (t+q) ≤
      Real.exp (q*(((r+1:ℕ):ℝ)*Real.log 3))*phaseZ (highStates (r+1) eps) beta t := by
  apply restricted_tilt _ _ _ _ _ _ hq
  intro i hi
  have hm := (high_mem _ _ _).mp hi
  exact ⟨hm.2.le,(state_log_bounds r i hm.1).2⟩

/-- A balanced field has at most one crossing when its common mass is positive. -/
theorem balance_strict_after (r : ℕ) (eps beta t q : ℝ)
    (he : 2*eps < Real.log 3) (hq : 0 < q)
    (hz : balance (r+1) eps beta t = 0)
    (hp : 0 < phaseZ (lowStates (r+1) eps) beta t) :
    0 < balance (r+1) eps beta (t+q) := by
  have hL := (low_tilt r eps beta t q hq.le).2
  have hH := (high_tilt r eps beta t q hq.le).1
  unfold balance at hz ⊢
  have heq : phaseZ (highStates (r+1) eps) beta t = phaseZ (lowStates (r+1) eps) beta t := by linarith
  rw [heq] at hH
  have hR : 0 < ((r+1:ℕ):ℝ) := by positivity
  have hs : ((r+1:ℕ):ℝ)*eps < ((r+1:ℕ):ℝ)*(Real.log 3-eps) :=
    mul_lt_mul_of_pos_left (by linarith) hR
  have hlt := mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hs hq)) hp
  linarith only [hL,hH,hlt]

theorem balanced_unique (r : ℕ) (eps beta t s : ℝ) (he : 2*eps < Real.log 3)
    (ht : balance (r+1) eps beta t = 0) (hs : balance (r+1) eps beta s = 0)
    (hpt : 0 < phaseZ (lowStates (r+1) eps) beta t)
    (hps : 0 < phaseZ (lowStates (r+1) eps) beta s) : t = s := by
  rcases lt_trichotomy t s with h | h | h
  · have hpos := balance_strict_after r eps beta t (s-t) he (sub_pos.mpr h) ht hpt
    rw [show t+(s-t)=s by ring,hs] at hpos
    exact (lt_irrefl _ hpos).elim
  · exact h
  · have hpos := balance_strict_after r eps beta s (t-s) he (sub_pos.mpr h) hs hps
    rw [show s+(t-s)=t by ring,ht] at hpos
    exact (lt_irrefl _ hpos).elim

end CollatzFormal.GeneralG95

#print axioms CollatzFormal.GeneralG95.restricted_tilt
#print axioms CollatzFormal.GeneralG95.low_tilt
#print axioms CollatzFormal.GeneralG95.high_tilt
#print axioms CollatzFormal.GeneralG95.balance_strict_after
#print axioms CollatzFormal.GeneralG95.balanced_unique
