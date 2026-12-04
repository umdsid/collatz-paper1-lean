import CollatzFormal.GeneralG03AdaptiveCost

namespace CollatzFormal.GeneralG18

/-- The next deletion cost crosses the threshold. No bounded overshoot
is required, including when the threshold is negative. -/
theorem adaptive_crossing (D : ℕ → ℝ) (T : ℝ) (r : ℕ)
    (hr : 0 < r) (hfinal : T < D r) :
    ∃ l < r, (l = 0 ∨ D l ≤ T) ∧ T < D (l+1) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hz : r = 0
    · subst r
      exact ⟨0, by omega, Or.inl rfl, hfinal⟩
    · by_cases h : D r ≤ T
      · exact ⟨r, by omega, Or.inr h, hfinal⟩
      · obtain ⟨l, hl, he, hn⟩ := ih (by omega) (lt_of_not_ge h)
        exact ⟨l, by omega, he, hn⟩

/-- Quantitative margin for reconstruction below a positive divisor. -/
theorem translation_below_divisor (C l r E d : ℝ)
    (hr : 0 < r) (hd : 0 < d) (hl : 0 ≤ l) (hlr : l ≤ r)
    (hC : C ≤ l*E/3) (hE : 2*r*E ≤ d) : C < d := by
  by_cases h : 0 ≤ E
  · have h1 := mul_le_mul_of_nonneg_right hlr h
    nlinarith only [h1, hC, hE, hd]
  · have h1 := mul_nonpos_of_nonneg_of_nonpos hl (le_of_lt (lt_of_not_ge h))
    linarith

/-- The retained-prefix entropy cost covers the crossing margin. -/
theorem crossing_entropy_bound (N r s c D T : ℝ)
    (hc : 0 ≤ c) (hD : T < D) (hN : N ≤ r*s-c*D) :
    N ≤ r*s-c*T := by
  have h := mul_le_mul_of_nonneg_left hD.le hc
  linarith

end CollatzFormal.GeneralG18

#print axioms CollatzFormal.GeneralG18.adaptive_crossing
#print axioms CollatzFormal.GeneralG18.translation_below_divisor
#print axioms CollatzFormal.GeneralG18.crossing_entropy_bound
