import CollatzFormal.GeneralG49ActualSectorEnvelope
import CollatzFormal.GeneralG52UniformDivisor
import CollatzFormal.GeneralG53CompositionCount

open scoped BigOperators
namespace CollatzFormal.GeneralG54
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG21 CollatzFormal.GeneralG25
open CollatzFormal.GeneralG29 CollatzFormal.GeneralG43 CollatzFormal.GeneralG44
open CollatzFormal.GeneralG47 CollatzFormal.GeneralG49 CollatzFormal.GeneralG52
open CollatzFormal.GeneralG53

theorem divisor_exp_bound (N J : ℕ) (hN : N ≠ 0) (hJ : 0<J) :
    (N.divisors.card:ℝ) ≤ Real.exp ((2^J:ℕ)*Real.log (J:ℝ)+Real.log (N:ℝ)/(J:ℝ)) := by
  have hcard : 0<N.divisors.card := Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hN⟩⟩
  have hc : 0<(N.divisors.card:ℝ) := by exact_mod_cast hcard
  have hj : 0<(J:ℝ) := by exact_mod_cast hJ
  have h := divisor_log_bound N J hN hJ
  have h' : Real.log (N.divisors.card:ℝ)*(J:ℝ) ≤
      ((2^J:ℕ)*Real.log (J:ℝ)+Real.log (N:ℝ)/(J:ℝ))*(J:ℝ) := by
    have hh : Real.log (N:ℝ)/(J:ℝ)*(J:ℝ)=Real.log (N:ℝ) := by field_simp [hj.ne']
    rw [add_mul,hh]
    nlinarith only [h]
  have he : Real.log (N.divisors.card:ℝ) ≤ (2^J:ℕ)*Real.log (J:ℝ)+Real.log (N:ℝ)/(J:ℝ) := by
    by_contra hn
    have hh := mul_lt_mul_of_pos_right (lt_of_not_ge hn) hj
    linarith only [hh,h']
  calc
    _ = Real.exp (Real.log (N.divisors.card:ℝ)) := (Real.exp_log hc).symm
    _ ≤ _ := Real.exp_le_exp.mpr he

/-- Actual attractive fixed-total sector lower bound. Its cardinality is the
binomial coefficient, not an assumed entropy approximation. -/
theorem actual_sector_lower_choose (r d : ℕ) (beta u : ℝ) (hu : 0≤u) :
    ((r+d).choose r:ℝ)*Real.exp (-beta*((r+1+d:ℕ):ℝ)*Real.log 2-u*Real.log (fixedGap (r+1) (r+1+d):ℝ)) ≤
      sectorPartition (r+1) (r+1+d) beta (-u) := by
  let K := r+1+d
  have hK : 0<K := by dsimp [K]; omega
  have hg : 0<fixedGap (r+1) K := fixed_gap_pos _ _ hK
  have hcount := fixedWords_card_choose r d
  change ((r+d).choose r:ℝ)*Real.exp (-beta*(K:ℝ)*Real.log 2-u*Real.log (fixedGap (r+1) K:ℝ)) ≤
    sectorPartition (r+1) K beta (-u)
  have hc : (fixedWords (r+1) K).card=(r+d).choose r := hcount
  rw [← hc]
  unfold sectorPartition
  calc
    _ = ∑ _w ∈ fixedWords (r+1) K, Real.exp (-beta*(K:ℝ)*Real.log 2-u*Real.log (fixedGap (r+1) K:ℝ)) := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro w hw
      have ht := (fixedWords_mem _ _ w).mp hw
      have hQ : 0<denominator w := denominator_pos w (by rw [ht.2.1]; exact hK)
      have hle : denominator w≤fixedGap (r+1) K := by
        rw [← fixed_gap_eq _ _ w hw]
        exact denominator_le_gap w
      have hlog := Real.log_le_log (by exact_mod_cast hQ : 0<(denominator w:ℝ)) (by exact_mod_cast hle : (denominator w:ℝ)≤(fixedGap (r+1) K:ℝ))
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_left hlog hu
      linarith only [hh]

/-- Concrete finite-sector envelope with the divisor-cardinality factor
eliminated by the explicit subpower estimate. -/
theorem actual_sector_explicit_envelope (r K J : ℕ) (hr : 0<r) (hK : r<K) (hJ : 0<J) (beta u : ℝ) :
    sectorPartition r K beta (-u) ≤
      Real.exp (-beta*(K:ℝ)*Real.log 2-u*Real.log (fixedGap r K:ℝ))*
      (prefactor r K*Real.exp ((r:ℝ)*entropy (slope r K))*
        (Real.exp ((2^J:ℕ)*Real.log (J:ℝ)+Real.log (fixedGap r K:ℝ)/(J:ℝ))*
          Real.exp (max 0 ((u-deletionCoeff (slope r K))*Real.log (fixedGap r K:ℝ))))) := by
  have hgap := fixed_gap_pos r K (by omega)
  apply (actual_sector_envelope r K hr hK beta u).trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by unfold prefactor; positivity)
  exact mul_le_mul_of_nonneg_right (divisor_exp_bound _ J hgap.ne' hJ) (Real.exp_nonneg _)

end CollatzFormal.GeneralG54

#print axioms CollatzFormal.GeneralG54.divisor_exp_bound
#print axioms CollatzFormal.GeneralG54.actual_sector_lower_choose
#print axioms CollatzFormal.GeneralG54.actual_sector_explicit_envelope
