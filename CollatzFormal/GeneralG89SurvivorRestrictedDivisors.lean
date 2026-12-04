import CollatzFormal.GeneralG88SurvivorBucketMargin

open scoped BigOperators
namespace CollatzFormal.GeneralG89
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG21 CollatzFormal.GeneralG22
open CollatzFormal.GeneralG25 CollatzFormal.GeneralG29 CollatzFormal.GeneralG31 CollatzFormal.GeneralG43
open CollatzFormal.GeneralG44 CollatzFormal.GeneralG47 CollatzFormal.GeneralG67
open CollatzFormal.GeneralG73 CollatzFormal.GeneralG74 CollatzFormal.GeneralG81
open CollatzFormal.GeneralG85 CollatzFormal.GeneralG88

noncomputable def restrictedWords (r K : ℕ) (eps : ℝ) : Finset (List ℕ) := by
  classical
  exact (survivorWords r K).filter (fun w =>
    (r:ℝ)*eps ≤ Real.log (denominator w:ℝ) ∧
    Real.log (denominator w:ℝ) ≤ (r:ℝ)*(Real.log 3-eps))

theorem restrictedWords_mem (r K : ℕ) (eps : ℝ) (w : List ℕ) :
    w ∈ restrictedWords r K eps ↔ w ∈ survivorWords r K ∧
      (r:ℝ)*eps ≤ Real.log (denominator w:ℝ) ∧
      Real.log (denominator w:ℝ) ≤ (r:ℝ)*(Real.log 3-eps) := by
  classical
  unfold restrictedWords
  exact Finset.mem_filter

theorem survivor_fixed_mem (r K : ℕ) (w : List ℕ) (hw : w ∈ survivorWords r K) :
    w ∈ fixedWords r K := by
  obtain ⟨hl,ht,hp,_⟩ := (survivorWords_mem r K w).mp hw
  exact (fixedWords_mem r K w).mpr ⟨hl,ht,hp⟩

theorem restricted_sector_admissible (r K : ℕ) (eps : ℝ)
    (hr : 0 < r) (he : 0 < eps) (hw : (restrictedWords r K eps).Nonempty) :
    r < K ∧ (K:ℝ)*Real.log 2 ≤ (r:ℝ)*Real.log 3 := by
  obtain ⟨w,hw⟩ := hw
  obtain ⟨hs,hi,_⟩ := (restrictedWords_mem r K eps w).mp hw
  obtain ⟨hl,ht,hp,hsv⟩ := (survivorWords_mem r K w).mp hs
  have hge : w.length ≤ valuationTotal w := positive_total_ge_length w hp
  rw [hl,ht] at hge
  have hne : K ≠ r := by
    intro heq
    have hall := equal_length_total_all_one w hp (ht.trans (heq.trans hl.symm))
    rw [hl] at hall
    obtain ⟨n,hn⟩ : ∃ n : ℕ, r = n+1 := ⟨r-1,by omega⟩
    have hden : denominator w = 1 := by
      rw [hall,hn,denominator_all_one]
    have hpos : 0 < (r:ℝ)*eps := mul_pos (by exact_mod_cast hr) he
    simp only [hden,Nat.cast_one,Real.log_one] at hi
    linarith only [hi,hpos]
  have had : (K:ℝ)*Real.log 2 ≤ (r:ℝ)*Real.log 3 := survivor_total r K w hs
  exact ⟨by omega,had⟩

noncomputable def restrictedBucket (r K d : ℕ) (eps : ℝ) : Finset (List ℕ) := by
  classical
  exact (restrictedWords r K eps).filter (fun w => cancellation w = d)

theorem restrictedBucket_mem (r K d : ℕ) (eps : ℝ) (w : List ℕ) :
    w ∈ restrictedBucket r K d eps ↔ w ∈ restrictedWords r K eps ∧ cancellation w = d := by
  classical
  unfold restrictedBucket
  exact Finset.mem_filter

/-- Exact decomposition over the actual cancellation divisors. -/
theorem restricted_divisor_partition (r K : ℕ) (eps beta t : ℝ) (hK : 0 < K) :
    partition (restrictedWords r K eps) beta t =
      ∑ d ∈ (fixedGap r K).divisors, partition (restrictedBucket r K d eps) beta t := by
  classical
  have hmaps : ∀ w ∈ restrictedWords r K eps, cancellation w ∈ (fixedGap r K).divisors := by
    intro w hw
    have hf := survivor_fixed_mem r K w ((restrictedWords_mem r K eps w).mp hw).1
    exact cancellation_divisor r K hK w hf
  unfold partition restrictedBucket
  exact (Finset.sum_fiberwise_of_maps_to hmaps (weight beta t)).symm

/-- The uniform rate is applied only to nonempty restricted survivor sectors. -/
theorem restricted_sector_from_margin (r K : ℕ) (hr : 0 < r)
    (beta eps eta : ℝ) (he : 0 < eps)
    (hm : ∀ k a : ℝ, 1 < k → k*Real.log 2 ≤ Real.log 3 →
      eps ≤ a → a ≤ Real.log 3-eps →
      bucketRate (Real.log 2) (Real.log 3) beta (freezingField beta)
        k (entropy k) (deletionCoeff k) a ≤ -beta*Real.log 2-eta) :
    partition (restrictedWords r K eps) beta (-freezingField beta) ≤
      prefactor r K*((fixedGap r K).divisors.card:ℝ)*
      Real.exp ((r:ℝ)*(-beta*Real.log 2-eta)+gapLoss r K) := by
  classical
  by_cases hn : (restrictedWords r K eps).Nonempty
  · obtain ⟨hK,had⟩ := restricted_sector_admissible r K eps hr he hn
    rw [restricted_divisor_partition r K eps beta (-freezingField beta) (by omega)]
    calc
      _ ≤ ∑ d ∈ (fixedGap r K).divisors,
        prefactor r K*Real.exp ((r:ℝ)*(-beta*Real.log 2-eta)+gapLoss r K) := by
        apply Finset.sum_le_sum
        intro d hd
        have hd' : 0 < d := by
          have hdd := (Nat.mem_divisors.mp hd).1
          have hgap := fixed_gap_pos r K (by omega)
          exact Nat.pos_of_dvd_of_pos hdd hgap
        have hW : ∀ w ∈ restrictedBucket r K d eps, w ∈ fixedWords r K ∧ cancellation w = d := by
          intro w hw
          obtain ⟨hw',hwd⟩ := (restrictedBucket_mem r K d eps w).mp hw
          exact ⟨survivor_fixed_mem r K w ((restrictedWords_mem r K eps w).mp hw').1,hwd⟩
        refine actual_bucket_from_margin _ r K d hr hK hd' beta eps eta had ?_ hW ?_ hm
        · intro w hw
          unfold gcdBucket
          exact Finset.mem_filter.mpr (hW w hw)
        · intro w hw
          exact ((restrictedWords_mem r K eps w).mp ((restrictedBucket_mem r K d eps w).mp hw).1).2
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    unfold partition prefactor
    simp only [Finset.sum_empty]
    positivity

end CollatzFormal.GeneralG89

#print axioms CollatzFormal.GeneralG89.restrictedWords_mem
#print axioms CollatzFormal.GeneralG89.survivor_fixed_mem
#print axioms CollatzFormal.GeneralG89.restricted_sector_admissible
#print axioms CollatzFormal.GeneralG89.restrictedBucket_mem
#print axioms CollatzFormal.GeneralG89.restricted_divisor_partition
#print axioms CollatzFormal.GeneralG89.restricted_sector_from_margin
