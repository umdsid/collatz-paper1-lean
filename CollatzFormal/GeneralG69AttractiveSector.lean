import CollatzFormal.GeneralG68WeightedDeletion

open scoped BigOperators
namespace CollatzFormal.GeneralG69
open CollatzFormal.GeneralG25 CollatzFormal.GeneralG43 CollatzFormal.GeneralG44 CollatzFormal.GeneralG45
open CollatzFormal.GeneralG46 CollatzFormal.GeneralG47 CollatzFormal.GeneralG64
open CollatzFormal.GeneralG68

/-- Actual attractive sector: weighted deletion, summed over exact gcd buckets.
No record-count hypothesis or gap-separation input is used here. -/
theorem actual_high_slope_sector (r K : ℕ) (hr : 0 < r) (hK : r < K)
    (beta u : ℝ) (hb : 0 < beta) (hu : 0 ≤ u)
    (hm : Real.log 3 ≤ CollatzFormal.GeneralG43.slope r K*Real.log 2) :
    sectorPartition r K beta (-u) ≤
      (((r+1:ℕ):ℝ)^2*((K+1:ℕ):ℝ)^2)*((fixedGap r K).divisors.card:ℝ)*
      Real.exp ((r:ℝ)*max (-beta*Real.log 2) (Real.log (geom (beta+u)))+
        u*((K:ℝ)*Real.log 2-Real.log (fixedGap r K:ℝ)+Real.log (r:ℝ))) := by
  let k := CollatzFormal.GeneralG43.slope r K
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hrel : (K:ℝ)=(r:ℝ)*k := by dsimp [k,CollatzFormal.GeneralG43.slope]; field_simp [hr'.ne'] <;> ring
  have hk : 1 < k := by
    dsimp [k,CollatzFormal.GeneralG43.slope]
    apply (lt_div_iff₀ hr').2
    simpa using (show (r:ℝ) < (K:ℝ) by exact_mod_cast hK)
  rw [actual_attractive_sector_identity r K (by omega)]
  have he := fixed_gcd_sum r K (by omega) (fun d : ℕ => Real.exp (u*Real.log (d:ℝ)))
  rw [he,Finset.mul_sum]
  calc
    _ = ∑ d ∈ (fixedGap r K).divisors, ((gcdBucket r K d).card:ℝ)*Real.exp (-beta*(K:ℝ)*Real.log 2-u*Real.log (fixedGap r K:ℝ)+u*Real.log (d:ℝ)) := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [Real.exp_add]
      ring
    _ ≤ ∑ _d ∈ (fixedGap r K).divisors, (((r+1:ℕ):ℝ)^2*((K+1:ℕ):ℝ)^2)*Real.exp ((r:ℝ)*max (-beta*Real.log 2) (Real.log (geom (beta+u)))+u*((K:ℝ)*Real.log 2-Real.log (fixedGap r K:ℝ)+Real.log (r:ℝ))) := by
      apply Finset.sum_le_sum
      intro d hd
      exact weighted_per_divisor (gcdBucket r K d) r K d (fixedGap r K) k beta u hr
        (positive_divisor r K d hd) hk hrel hm hb hu
        (fun w hw => (divisorWords_mem r K d w).mp (gcdBucket_subset r K d hw))
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; ring

/-- The canonical endpoint for slopes up to two is exactly zero entropy
at full cancellation. For larger slopes it is log(k-1). -/
theorem canonical_cancellation_endpoint (k : ℝ) (hk : 1 < k) :
    entropy k-deletionCoeff k*growthScale k =
      max 0 (entropy k-((Real.log k-Real.log (k-1))/Real.log 2)*growthScale k) := by
  have hm : 0 < growthScale k := (Real.log_pos (by norm_num : (1:ℝ) < 3)).trans_le (le_max_left _ _)
  have he : entropy k/growthScale k*growthScale k=entropy k := by field_simp [hm.ne']
  unfold deletionCoeff
  rcases le_total (entropy k/growthScale k) ((Real.log k-Real.log (k-1))/Real.log 2) with h | h
  · rw [min_eq_left h,he]
    have h' := mul_le_mul_of_nonneg_right h hm.le
    rw [he] at h'
    rw [max_eq_left (by linarith only [h'])]
    ring
  · rw [min_eq_right h]
    have h' := mul_le_mul_of_nonneg_right h hm.le
    rw [he] at h'
    rw [max_eq_right (by linarith only [h'])]

end CollatzFormal.GeneralG69

#print axioms CollatzFormal.GeneralG69.actual_high_slope_sector
#print axioms CollatzFormal.GeneralG69.canonical_cancellation_endpoint
