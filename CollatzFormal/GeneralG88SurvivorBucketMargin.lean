import CollatzFormal.GeneralG87SurvivorCoexistenceMargin

open scoped BigOperators
namespace CollatzFormal.GeneralG88
open CollatzFormal.GeneralG21 CollatzFormal.GeneralG25 CollatzFormal.GeneralG29
open CollatzFormal.GeneralG31 CollatzFormal.GeneralG43 CollatzFormal.GeneralG44
open CollatzFormal.GeneralG47 CollatzFormal.GeneralG67 CollatzFormal.GeneralG77
open CollatzFormal.GeneralG81 CollatzFormal.GeneralG85 CollatzFormal.GeneralG86

/-- A restricted actual gcd bucket, using the ideal-gap margin and the
certified actual-gap correction. Empty buckets require no denominator choice. -/
theorem actual_bucket_from_margin (W : Finset (List ℕ)) (r K d : ℕ)
    (hr : 0 < r) (hK : r < K) (hd : 0 < d)
    (beta eps eta : ℝ) (had : (K:ℝ)*Real.log 2 ≤ (r:ℝ)*Real.log 3)
    (hsub : W ⊆ gcdBucket r K d)
    (hW : ∀ w ∈ W, w ∈ fixedWords r K ∧ cancellation w = d)
    (hI : ∀ w ∈ W, (r:ℝ)*eps ≤ Real.log (denominator w:ℝ) ∧
      Real.log (denominator w:ℝ) ≤ (r:ℝ)*(Real.log 3-eps))
    (hm : ∀ k a : ℝ, 1 < k → k*Real.log 2 ≤ Real.log 3 →
      eps ≤ a → a ≤ Real.log 3-eps →
      bucketRate (Real.log 2) (Real.log 3) beta (freezingField beta)
        k (entropy k) (deletionCoeff k) a ≤ -beta*Real.log 2-eta) :
    partition W beta (-freezingField beta) ≤ prefactor r K *
      Real.exp ((r:ℝ)*(-beta*Real.log 2-eta)+gapLoss r K) := by
  classical
  by_cases hne : W.Nonempty
  · obtain ⟨w,hw⟩ := hne
    let R : ℝ := r
    let k := CollatzFormal.GeneralG43.slope r K
    let c := deletionCoeff k
    let D := Real.log (fixedGap r K:ℝ)
    let L := gapLoss r K
    let a := (D-Real.log (d:ℝ))/R
    let u := freezingField beta
    have hR : 0 < R := by dsimp [R]; exact_mod_cast hr
    have hk : 1 < k := by
      unfold k CollatzFormal.GeneralG43.slope
      apply (lt_div_iff₀ (show 0 < (r:ℝ) by exact_mod_cast hr)).2
      simpa using (show (r:ℝ) < (K:ℝ) by exact_mod_cast hK)
    have hg : k*Real.log 2 ≤ Real.log 3 := admissible_slope r K hr had
    have hrel : (K:ℝ) = R*k := by
      dsimp [R,k,CollatzFormal.GeneralG43.slope]
      field_simp [show (r:ℝ) ≠ 0 by exact_mod_cast hr.ne'] <;> ring
    have hD : D = R*Real.log 3-L := by
      dsimp [D,L,R,gapLoss]
      rw [max_eq_left had]
      ring
    have hA : R*a = D-Real.log (d:ℝ) := by
      dsimp [a]
      field_simp [hR.ne'] <;> ring
    have hlog := actual_log_denominator r K (by omega) w (hW w hw).1
    rw [(hW w hw).2] at hlog
    change Real.log (denominator w:ℝ) = D-Real.log (d:ℝ) at hlog
    have hI' := hI w hw
    rw [hlog,← hA] at hI'
    change R*eps ≤ R*a ∧ R*a ≤ R*(Real.log 3-eps) at hI'
    have ha : eps ≤ a := by
      by_contra! hbad
      exact (not_lt_of_ge hI'.1) (mul_lt_mul_of_pos_left hbad hR)
    have ha' : a ≤ Real.log 3-eps := by
      by_contra! hbad
      exact (not_lt_of_ge hI'.2) (mul_lt_mul_of_pos_left hbad hR)
    have hh := hm k a hk hg ha ha'
    have hc : c ≤ 1 := deletionCoeff_le_one k hk
    have hL : 0 ≤ L := gapLoss_nonnegative r K (by omega)
    have hcorr := mul_le_mul_of_nonneg_right hc hL
    have hrate := mul_le_mul_of_nonneg_left hh hR.le
    have hexp : R*entropy k-c*Real.log (d:ℝ)-beta*(K:ℝ)*Real.log 2-
        u*(D-Real.log (d:ℝ)) = R*bucketRate (Real.log 2) (Real.log 3) beta u
          k (entropy k) c a+c*L := by
      unfold bucketRate
      linear_combination (-beta*Real.log 2)*hrel + (-c)*hD - (c-u)*hA
    have hB : R*entropy k-c*Real.log (d:ℝ)-beta*(K:ℝ)*Real.log 2-
        u*(D-Real.log (d:ℝ)) ≤ R*(-beta*Real.log 2-eta)+L := by
      rw [hexp]
      change R*bucketRate (Real.log 2) (Real.log 3) beta u k (entropy k) c a ≤ _ at hrate
      linarith only [hrate,hcorr]
    apply (actual_restricted_sector_bound W r K d hr hK hd beta (freezingField beta) hsub hW).trans
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hB)
    unfold prefactor
    positivity
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    unfold partition
    simp only [Finset.sum_empty]
    unfold prefactor
    positivity

end CollatzFormal.GeneralG88

#print axioms CollatzFormal.GeneralG88.actual_bucket_from_margin
