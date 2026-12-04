import CollatzFormal.GeneralG46ActualCancellationMoment
import CollatzFormal.GeneralG29ActualDenominator

open scoped BigOperators
namespace CollatzFormal.GeneralG47
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG21 CollatzFormal.GeneralG25
open CollatzFormal.GeneralG29 CollatzFormal.GeneralG43 CollatzFormal.GeneralG44 CollatzFormal.GeneralG46

noncomputable def sectorPartition (r K : ℕ) (beta t : ℝ) : ℝ :=
  ∑ w ∈ fixedWords r K, Real.exp (-beta*(K:ℝ)*Real.log 2+t*Real.log (denominator w:ℝ))

theorem actual_log_denominator (r K : ℕ) (hK : 0<K) (w : List ℕ)
    (hw : w ∈ fixedWords r K) :
    Real.log (denominator w:ℝ)=Real.log (fixedGap r K:ℝ)-Real.log (cancellation w:ℝ) := by
  obtain ⟨_,ht,_⟩ := (fixedWords_mem r K w).mp hw
  have hq : 0 < denominator w := denominator_pos w (by rw [ht]; exact hK)
  have hd := fixed_gap_pos r K hK
  have he : denominator w*cancellation w=fixedGap r K := (denominator_exact w).trans (fixed_gap_eq r K w hw)
  have hg : 0<cancellation w := by
    by_contra hn
    have hz : cancellation w=0 := by omega
    rw [hz,mul_zero] at he
    omega
  have he' : (denominator w:ℝ)*(cancellation w:ℝ)=(fixedGap r K:ℝ) := by exact_mod_cast he
  have hl := congrArg Real.log he'
  rw [Real.log_mul (by exact_mod_cast hq.ne' : (denominator w:ℝ)≠0)
    (by exact_mod_cast hg.ne' : (cancellation w:ℝ)≠0)] at hl
  linarith only [hl]

theorem actual_attractive_sector_identity (r K : ℕ) (hK : 0<K) (beta u : ℝ) :
    sectorPartition r K beta (-u)=
      Real.exp (-beta*(K:ℝ)*Real.log 2-u*Real.log (fixedGap r K:ℝ))*
      ∑ w ∈ fixedWords r K, Real.exp (u*Real.log (cancellation w:ℝ)) := by
  unfold sectorPartition
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  rw [actual_log_denominator r K hK w hw,← Real.exp_add]
  congr 1
  ring

theorem actual_attractive_sector_bound (r K : ℕ) (hr : 0<r) (hK : r<K) (beta u : ℝ) :
    sectorPartition r K beta (-u) ≤
      Real.exp (-beta*(K:ℝ)*Real.log 2-u*Real.log (fixedGap r K:ℝ))*
      (prefactor r K*Real.exp ((r:ℝ)*entropy (slope r K))*
        ∑ d ∈ (fixedGap r K).divisors,
          Real.exp ((u-deletionCoeff (slope r K))*Real.log (d:ℝ))) := by
  rw [actual_attractive_sector_identity r K (by omega)]
  exact mul_le_mul_of_nonneg_left (actual_cancellation_moment r K hr hK u) (Real.exp_nonneg _)

end CollatzFormal.GeneralG47

#print axioms CollatzFormal.GeneralG47.actual_log_denominator
#print axioms CollatzFormal.GeneralG47.actual_attractive_sector_identity
#print axioms CollatzFormal.GeneralG47.actual_attractive_sector_bound
