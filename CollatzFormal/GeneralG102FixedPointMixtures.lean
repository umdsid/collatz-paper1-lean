import Mathlib

namespace CollatzFormal.GeneralG102

/-- Fixed point of the composition of two affine maps, expressed without division. -/
theorem fixedpoint_chord (a b q p Q : ℝ)
    (hQ : (1-b*a)*Q=b*(1-a)*q+(1-b)*p) :
    (b*a-1)*Q=b*(a-1)*q+(b-1)*p := by
  nlinarith only [hQ]

/-- Convexity for arbitrary switching between expanding blocks. -/
theorem expanding_chord_bounds (a b q p Q lo hi : ℝ)
    (ha : 1 < a) (hb : 1 < b)
    (hQ : (1-b*a)*Q=b*(1-a)*q+(1-b)*p)
    (hq : lo ≤ q ∧ q ≤ hi) (hp : lo ≤ p ∧ p ≤ hi) :
    lo ≤ Q ∧ Q ≤ hi := by
  have hw1 : 0 ≤ b*(a-1) := mul_nonneg (by linarith) (by linarith)
  have hw2 : 0 ≤ b-1 := by linarith
  have hw : 0 < b*a-1 := by nlinarith only [ha,hb,mul_pos (sub_pos.mpr hb) (sub_pos.mpr ha)]
  have h := fixedpoint_chord a b q p Q hQ
  have hsum : b*(a-1)+(b-1)=b*a-1 := by ring
  constructor
  · have hle : (b*a-1)*lo ≤ (b*a-1)*Q := by
      calc
        _ = b*(a-1)*lo+(b-1)*lo := by rw [← hsum] <;> ring
        _ ≤ b*(a-1)*q+(b-1)*p := add_le_add (mul_le_mul_of_nonneg_left hq.1 hw1) (mul_le_mul_of_nonneg_left hp.1 hw2)
        _ = _ := h.symm
    by_contra hn
    exact (not_lt_of_ge hle) (mul_lt_mul_of_pos_left (lt_of_not_ge hn) hw)
  · have hle : (b*a-1)*Q ≤ (b*a-1)*hi := by
      calc
        _ = b*(a-1)*q+(b-1)*p := h
        _ ≤ b*(a-1)*hi+(b-1)*hi := add_le_add (mul_le_mul_of_nonneg_left hq.2 hw1) (mul_le_mul_of_nonneg_left hp.2 hw2)
        _ = _ := by rw [← hsum] <;> ring
    by_contra hn
    exact (not_lt_of_ge hle) (mul_lt_mul_of_pos_left (lt_of_not_ge hn) hw)

/-- No stochastic independence is needed to propagate the interval under repeated composition. -/
theorem expanding_mixture_bounds (lam q L Q : ℕ → ℝ) (lo hi : ℝ)
    (hl : ∀ j, 1 < lam j) (hq : ∀ j, lo ≤ q j ∧ q j ≤ hi)
    (hL0 : L 0=lam 0) (hQ0 : Q 0=q 0)
    (hL : ∀ j, L (j+1)=lam (j+1)*L j)
    (hQ : ∀ j, (1-L (j+1))*Q (j+1)=lam (j+1)*(1-L j)*Q j+(1-lam (j+1))*q (j+1))
    (n : ℕ) : 1 < L n ∧ lo ≤ Q n ∧ Q n ≤ hi := by
  induction n with
  | zero => rw [hL0,hQ0]; exact ⟨hl 0,hq 0⟩
  | succ n ih =>
    have hnew := hl (n+1)
    have hpos : 1 < L (n+1) := by
      rw [hL]
      nlinarith only [ih.1,hnew,mul_pos (sub_pos.mpr hnew) (sub_pos.mpr ih.1)]
    refine ⟨hpos, expanding_chord_bounds (L n) (lam (n+1)) (Q n) (q (n+1)) (Q (n+1)) lo hi ih.1 hnew ?_ ih.2 (hq (n+1))⟩
    have hh := hQ n
    rw [hL] at hh
    exact hh

end CollatzFormal.GeneralG102

#print axioms CollatzFormal.GeneralG102.fixedpoint_chord
#print axioms CollatzFormal.GeneralG102.expanding_chord_bounds
#print axioms CollatzFormal.GeneralG102.expanding_mixture_bounds
