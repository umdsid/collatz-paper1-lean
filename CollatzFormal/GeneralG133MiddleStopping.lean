import CollatzFormal.GeneralG127StoppingFiber

namespace CollatzFormal.GeneralG133

/-- The middle block is unique in a fixed denominator fiber once both
exterior blocks determine a sufficiently narrow numerator interval. -/
theorem unique_middle (G d D a B C delta shift Q W : ℕ)
    (hu : Nat.Coprime d (a*B)) (h1 : d ∣ (a*B)*C+shift)
    (h2 : d ∣ (a*B)*(C+delta)+shift) (hf : d*D=G)
    (hQ : D ≤ Q) (hw : delta ≤ W) (hc : Q*W < G) : delta=0 :=
  GeneralG127.unique_reverse G d D (a*B) C delta shift Q W
    hu h1 h2 hf hQ hw hc

/-- Prefix valuation and suffix length supply complementary precision. -/
theorem two_ended_cut (W Q G B a V : ℝ)
    (hQ : 0 ≤ Q) (hB : 0 < B) (ha : 0 < a)
    (hW : W ≤ V/(B*a)) (hcut : Q*V < G*(B*a)) : Q*W < G :=
  GeneralG127.stop_budget W Q G (B*a) V hQ (mul_pos hB ha) hW hcut

/-- The two-sided precision is additive in logarithmic coordinates. -/
theorem precision_sum (B a : ℝ) (hB : 0 < B) (ha : 0 < a) :
    Real.log (B*a)=Real.log B+Real.log a :=
  Real.log_mul hB.ne' ha.ne'

end CollatzFormal.GeneralG133

#print axioms CollatzFormal.GeneralG133.unique_middle
#print axioms CollatzFormal.GeneralG133.two_ended_cut
#print axioms CollatzFormal.GeneralG133.precision_sum
