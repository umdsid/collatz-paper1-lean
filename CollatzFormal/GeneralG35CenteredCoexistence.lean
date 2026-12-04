import Mathlib

open scoped BigOperators
namespace CollatzFormal.GeneralG35
noncomputable def logistic (x : ℝ) : ℝ := 1/(1+Real.exp (-x))

theorem logistic_weight (A B x : ℝ) (hA : 0 < A) (hB : B = A*Real.exp (-x)) :
    A/(A+B) = logistic x := by
  rw [hB]
  unfold logistic
  have he : A+A*Real.exp (-x) = A*(1+Real.exp (-x)) := by ring
  rw [he]
  have hp : 0 < 1+Real.exp (-x) := by positivity
  field_simp [hA.ne', hp.ne']

theorem logistic_bounds (x : ℝ) : 0 < logistic x ∧ logistic x < 1 := by
  unfold logistic
  have hp : 0 < 1+Real.exp (-x) := by positivity
  constructor
  · exact div_pos (by norm_num) hp
  · apply (div_lt_iff₀ hp).2
    linarith [Real.exp_pos (-x)]

theorem two_sector_response (w g : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    0 ≤ g^2*w*(1-w) := by positivity

end CollatzFormal.GeneralG35

#print axioms CollatzFormal.GeneralG35.logistic_weight
#print axioms CollatzFormal.GeneralG35.logistic_bounds
#print axioms CollatzFormal.GeneralG35.two_sector_response
