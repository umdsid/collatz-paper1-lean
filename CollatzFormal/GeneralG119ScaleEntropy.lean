import CollatzFormal.GeneralG117MixturePacking

namespace CollatzFormal.GeneralG119

/-- Scale-dependent packing threshold expressed as an exact exponential identity. -/
theorem packing_exponent (s l g alpha eta : ℝ) :
    Real.exp (s*g+eta) * (Real.exp (alpha*(s+l)))^2 /
      Real.exp ((s+l)*g) =
      Real.exp (2*alpha*(s+l)-l*g+eta) := by
  rw [pow_two, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
  congr 1 <;> ring

/-- A bound on count implies a bound on log count; count is nonempty. -/
theorem log_packing_bound (M G Q W : ℝ)
    (hM : 0 < M) (hG : 0 < G) (hQ : 0 ≤ Q) (hW : 0 ≤ W)
    (h : M ≤ 1+Q^2*W/G) :
    Real.log M ≤ Real.log (1+Q^2*W/G) :=
  Real.log_le_log hM h

/-- Strict packing below unit separation forces at most one member. -/
theorem count_at_most_one (m : ℕ) (G Q W : ℝ)
    (hG : 0 < G) (hp : (m : ℝ)*G ≤ Q^2*W)
    (hgap : Q^2*W < G) : m = 0 := by
  by_contra hn
  have hm : (1 : ℝ) ≤ (m : ℝ) := by
    have hmN : 1 ≤ m := by omega
    exact_mod_cast hmN
  have hh := mul_le_mul_of_nonneg_right hm hG.le
  simp only [one_mul] at hh
  linarith only [hh,hp,hgap]

end CollatzFormal.GeneralG119

#print axioms CollatzFormal.GeneralG119.packing_exponent
#print axioms CollatzFormal.GeneralG119.log_packing_bound
#print axioms CollatzFormal.GeneralG119.count_at_most_one
