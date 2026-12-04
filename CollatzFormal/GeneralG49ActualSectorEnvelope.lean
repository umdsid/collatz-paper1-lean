import CollatzFormal.GeneralG47ActualSectorWeight

open scoped BigOperators
namespace CollatzFormal.GeneralG49
open CollatzFormal.GeneralG25 CollatzFormal.GeneralG43 CollatzFormal.GeneralG44
open CollatzFormal.GeneralG45 CollatzFormal.GeneralG47

/-- The actual divisor sum has a finite endpoint envelope. This leaves the
classical divisor-cardinality and multiplier-gap asymptotics explicit. -/
theorem actual_divisor_envelope (r K : ℕ) (hK : 0<K) (a : ℝ) :
    ∑ d ∈ (fixedGap r K).divisors, Real.exp (a*Real.log (d:ℝ)) ≤
      ((fixedGap r K).divisors.card:ℝ)*Real.exp (max 0 (a*Real.log (fixedGap r K:ℝ))) := by
  calc
    _ ≤ ∑ _d ∈ (fixedGap r K).divisors, Real.exp (max 0 (a*Real.log (fixedGap r K:ℝ))) := by
      apply Finset.sum_le_sum
      intro d hd
      have hpos := positive_divisor r K d hd
      have hle : d ≤ fixedGap r K := Nat.le_of_dvd (fixed_gap_pos r K hK) (Nat.mem_divisors.mp hd).1
      have hlog : Real.log (d:ℝ) ≤ Real.log (fixedGap r K:ℝ) :=
        Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)
      have hzero : 0≤Real.log (d:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤d by omega))
      apply Real.exp_le_exp.mpr
      by_cases ha : 0≤a
      · exact (mul_le_mul_of_nonneg_left hlog ha).trans (le_max_right _ _)
      · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha) hzero).trans (le_max_left _ _)
    _ = _ := by simp [nsmul_eq_mul]

/-- Concrete finite-sector upper bound on the actual partition. The logarithmic
loss from near resonance has not been discarded. -/
theorem actual_sector_envelope (r K : ℕ) (hr : 0<r) (hK : r<K) (beta u : ℝ) :
    sectorPartition r K beta (-u) ≤
      Real.exp (-beta*(K:ℝ)*Real.log 2-u*Real.log (fixedGap r K:ℝ))*
      (prefactor r K*Real.exp ((r:ℝ)*entropy (slope r K))*
        (((fixedGap r K).divisors.card:ℝ)*
          Real.exp (max 0 ((u-deletionCoeff (slope r K))*Real.log (fixedGap r K:ℝ))))) := by
  apply (actual_attractive_sector_bound r K hr hK beta u).trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  apply mul_le_mul_of_nonneg_left (actual_divisor_envelope r K (by omega) _) _
  unfold prefactor
  positivity

end CollatzFormal.GeneralG49

#print axioms CollatzFormal.GeneralG49.actual_divisor_envelope
#print axioms CollatzFormal.GeneralG49.actual_sector_envelope
