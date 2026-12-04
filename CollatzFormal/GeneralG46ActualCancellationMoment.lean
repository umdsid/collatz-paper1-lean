import CollatzFormal.GeneralG45ActualDivisorTail

open scoped BigOperators
namespace CollatzFormal.GeneralG46
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG21 CollatzFormal.GeneralG25
open CollatzFormal.GeneralG43 CollatzFormal.GeneralG44 CollatzFormal.GeneralG45

/-- Exact decomposition by actual gcd. Written using finite indicators to avoid
an assumed probabilistic law or an assumed bucket decomposition. -/
theorem fixed_gcd_sum (r K : ℕ) (hK : 0<K) (f : ℕ → ℝ) :
    ∑ w ∈ fixedWords r K, f (cancellation w) =
      ∑ d ∈ (fixedGap r K).divisors, ((gcdBucket r K d).card:ℝ)*f d := by
  classical
  calc
    _ = ∑ w ∈ fixedWords r K, ∑ d ∈ (fixedGap r K).divisors,
        (if cancellation w=d then f d else 0) := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [Finset.sum_eq_single (cancellation w)]
      · simp
      · intro d hd hne
        simp [Ne.symm hne]
      · intro hnot
        exact False.elim (hnot (cancellation_divisor r K hK w hw))
    _ = ∑ d ∈ (fixedGap r K).divisors, ∑ w ∈ fixedWords r K,
        (if cancellation w=d then f d else 0) := by rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [← Finset.sum_filter]
      change (∑ _w ∈ gcdBucket r K d, f d) = _
      simp [nsmul_eq_mul]

/-- Unnormalized actual cancellation moment, with the precise weighted divisor
budget as its only remaining arithmetic factor. -/
theorem actual_cancellation_moment (r K : ℕ) (hr : 0<r) (hK : r<K) (a : ℝ) :
    ∑ w ∈ fixedWords r K, Real.exp (a*Real.log (cancellation w:ℝ)) ≤
      prefactor r K*Real.exp ((r:ℝ)*entropy (slope r K))*
      ∑ d ∈ (fixedGap r K).divisors,
        Real.exp ((a-deletionCoeff (slope r K))*Real.log (d:ℝ)) := by
  have hsum :
      (∑ w ∈ fixedWords r K, Real.exp (a * Real.log (cancellation w : ℝ))) =
        ∑ d ∈ (fixedGap r K).divisors,
          ((gcdBucket r K d).card : ℝ) * Real.exp (a * Real.log (d : ℝ)) :=
    fixed_gcd_sum r K (by omega) (fun d : ℕ => Real.exp (a * Real.log (d : ℝ)))
  rw [hsum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  calc
    _ ≤ (prefactor r K*Real.exp ((r:ℝ)*entropy (slope r K)-
          deletionCoeff (slope r K)*Real.log (d:ℝ)))*Real.exp (a*Real.log (d:ℝ)) :=
      mul_le_mul_of_nonneg_right (actual_bucket_bound r K d hr hK (positive_divisor r K d hd)) (Real.exp_nonneg _)
    _ = prefactor r K*Real.exp (((r:ℝ)*entropy (slope r K)-
          deletionCoeff (slope r K)*Real.log (d:ℝ))+a*Real.log (d:ℝ)) := by
      rw [Real.exp_add]
      ring
    _ = _ := by
      rw [show ((r:ℝ)*entropy (slope r K)-deletionCoeff (slope r K)*Real.log (d:ℝ))+
          a*Real.log (d:ℝ) = (r:ℝ)*entropy (slope r K)+
          (a-deletionCoeff (slope r K))*Real.log (d:ℝ) by ring, Real.exp_add]
      ring

end CollatzFormal.GeneralG46

#print axioms CollatzFormal.GeneralG46.fixed_gcd_sum
#print axioms CollatzFormal.GeneralG46.actual_cancellation_moment
