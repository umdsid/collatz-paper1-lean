import Mathlib

namespace CollatzFormal.GeneralG03

/-- A positive valuation makes the adaptive deletion cost increase. -/
theorem cost_increment (m k h a : ℝ) (hh : 0 ≤ h) (ha : 1 ≤ a)
    (hm : k*h ≤ m) : h ≤ m + (a-k)*h := by
  have h' := mul_nonneg (sub_nonneg.mpr ha) hh
  nlinarith only [h', hm]

/-- The tangent entropy cost pays for both length and valuation excess. -/
theorem entropy_cost (c m s h sp l delta : ℝ)
    (hl : 0 ≤ l) (hd : 0 ≤ delta)
    (hc1 : c*m ≤ s) (hc2 : c*h ≤ sp) :
    c*(l*m + delta*h) ≤ l*s + delta*sp := by
  calc
    c*(l*m + delta*h) = l*(c*m) + delta*(c*h) := by ring
    _ ≤ l*s + delta*sp := add_le_add (mul_le_mul_of_nonneg_left hc1 hl) (mul_le_mul_of_nonneg_left hc2 hd)

/-- Convert a deletion bound into the denominator entropy chord.
The count estimate and the Diophantine gap estimate are explicit hypotheses. -/
theorem entropy_chord (N s c m B V R err : ℝ)
    (hc : c*m = s) (hgap : V = m-B-R)
    (hcount : N ≤ s-c*B+err) : N ≤ c*V+c*R+err := by
  nlinarith only [hc, hcount, congrArg (fun x : ℝ => c*x) hgap]

end CollatzFormal.GeneralG03

#print axioms CollatzFormal.GeneralG03.cost_increment
#print axioms CollatzFormal.GeneralG03.entropy_cost
#print axioms CollatzFormal.GeneralG03.entropy_chord
