import Mathlib

namespace CollatzFormal.GeneralG04

theorem chord_identity (s e g u l : ℝ) :
    l*s-e-u*(l*g) = l*(s-e-u*g)+(1-l)*(-e) := by ring

theorem chord_le_max (A B l : ℝ) (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    l*A+(1-l)*B ≤ max A B := by
  have hA := mul_le_mul_of_nonneg_left (le_max_left A B) h0
  have hB := mul_le_mul_of_nonneg_left (le_max_right A B) (sub_nonneg.mpr h1)
  nlinarith only [hA, hB]

theorem chord_strict_interior (A B M l : ℝ)
    (h0 : 0 < l) (h1 : l < 1) (hA : A ≤ M) (hB : B ≤ M)
    (hstrict : A < M ∨ B < M) : l*A+(1-l)*B < M := by
  rcases hstrict with h | h
  · have h2 := mul_lt_mul_of_pos_left h h0
    have h3 := mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr h1.le)
    nlinarith only [h2,h3]
  · have h2 := mul_le_mul_of_nonneg_left hA h0.le
    have h3 := mul_lt_mul_of_pos_left h (sub_pos.mpr h1)
    nlinarith only [h2,h3]

end CollatzFormal.GeneralG04

#print axioms CollatzFormal.GeneralG04.chord_identity
#print axioms CollatzFormal.GeneralG04.chord_le_max
#print axioms CollatzFormal.GeneralG04.chord_strict_interior
