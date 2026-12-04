import CollatzFormal.GeneralG125ReverseFiber
import CollatzFormal.GeneralG121LinearPacking

namespace CollatzFormal.GeneralG127

/-- A strict span cutoff rules out distinct members in a single fiber. -/
theorem strict_fiber (G Q delta W : ℕ)
    (hs : G ≤ Q*delta) (hw : delta ≤ W) (hc : Q*W < G) : False := by
  exact (not_lt_of_ge (hs.trans (Nat.mul_le_mul_left Q hw))) hc

/-- Fixed prefix and denominator, with a certified strict numerator-span budget. -/
theorem unique_reverse (G d D B C delta shift Q W : ℕ)
    (hB : Nat.Coprime d B) (h1 : d ∣ B*C+shift)
    (h2 : d ∣ B*(C+delta)+shift) (hf : d*D = G)
    (hQ : D ≤ Q) (hw : delta ≤ W) (hc : Q*W < G) : delta = 0 := by
  by_contra hn
  have hd : 0 < delta := by omega
  exact strict_fiber G Q delta W
    (GeneralG125.reverse_spacing G d D B C delta shift Q hB h1 h2 hf hd hQ) hw hc

/-- Stopping cut: the prefix precision dominates the remaining span. -/
theorem stop_budget (W Q G B V : ℝ)
    (hQ : 0 ≤ Q) (hB : 0 < B)
    (hW : W ≤ V/B) (hcut : Q*V < G*B) : Q*W < G := by
  have h1 := mul_le_mul_of_nonneg_left hW hQ
  have h2 : Q*(V/B) < G := by
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ hB).2 hcut
  exact lt_of_le_of_lt h1 h2

end CollatzFormal.GeneralG127

#print axioms CollatzFormal.GeneralG127.strict_fiber
#print axioms CollatzFormal.GeneralG127.unique_reverse
#print axioms CollatzFormal.GeneralG127.stop_budget
