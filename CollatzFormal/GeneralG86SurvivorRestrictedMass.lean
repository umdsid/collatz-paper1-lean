import CollatzFormal.GeneralG85SurvivorRestrictedChord
import CollatzFormal.GeneralG83SurvivorGibbsBridge

open scoped BigOperators
namespace CollatzFormal.GeneralG86
open CollatzFormal.GeneralG74 CollatzFormal.GeneralG82 CollatzFormal.GeneralG83

/-- Aggregating a subexponential number of exponentially suppressed buckets. -/
theorem restricted_sum_bound {α : Type*} (I : Finset α) (m : α → ℝ)
    (R P delta eps : ℝ) (hR : 0 ≤ R)
    (hcard : (I.card:ℝ) ≤ Real.exp (R*eps))
    (hm : ∀ i ∈ I, m i ≤ Real.exp (R*(P-delta))) :
    (∑ i ∈ I, m i) ≤ Real.exp (R*(P-delta+eps)) := by
  calc
    _ ≤ ∑ i ∈ I, Real.exp (R*(P-delta)) := Finset.sum_le_sum hm
    _ = (I.card:ℝ)*Real.exp (R*(P-delta)) := by simp
    _ ≤ Real.exp (R*eps)*Real.exp (R*(P-delta)) :=
      mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Exact ground word supplies a nonasymptotic normalization lower bound. -/
theorem actual_ground_partition_lower (r : ℕ) (beta t : ℝ) :
    Real.exp (-beta*((r+1:ℕ):ℝ)*Real.log 2) ≤
      jointPartition (states (r+1)) exponent logDenominator beta t := by
  rw [survivor_joint_partition]
  exact survivor_ground_lower r beta t

/-- A restricted mass bound at the ground pressure implies exponential
suppression, without any convergence assumption for the full pressure. -/
theorem actual_restricted_ground_ratio (r : ℕ) (E : Finset State)
    (beta t delta : ℝ)
    (hm : jointPartition E exponent logDenominator beta t ≤
      Real.exp (-beta*((r+1:ℕ):ℝ)*Real.log 2-delta*((r+1:ℕ):ℝ))) :
    gibbs (r+1) E beta t ≤ Real.exp (-delta*((r+1:ℕ):ℝ)) := by
  unfold gibbs
  have hz := jointPartition_pos (states (r+1)) exponent logDenominator beta t (survivor_states_nonempty r)
  apply (div_le_iff₀ hz).2
  calc
    _ ≤ Real.exp (-beta*((r+1:ℕ):ℝ)*Real.log 2-delta*((r+1:ℕ):ℝ)) := hm
    _ = Real.exp (-delta*((r+1:ℕ):ℝ))*Real.exp (-beta*((r+1:ℕ):ℝ)*Real.log 2) := by
      rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (actual_ground_partition_lower r beta t) (Real.exp_nonneg _)

/-- The exact finite-word Gibbs ratio, from a bucket covering and strict
restricted rate. The covering and uniform rate estimates remain explicit. -/
theorem actual_restricted_bucket_ratio {α : Type*} (r : ℕ) (E : Finset State)
    (I : Finset α) (m : α → ℝ) (beta t delta eps : ℝ)
    (hcard : (I.card:ℝ) ≤ Real.exp (((r+1:ℕ):ℝ)*eps))
    (hcover : jointPartition E exponent logDenominator beta t ≤ ∑ i ∈ I, m i)
    (hm : ∀ i ∈ I, m i ≤ Real.exp (((r+1:ℕ):ℝ)*(-beta*Real.log 2-delta))) :
    gibbs (r+1) E beta t ≤ Real.exp (-(delta-eps)*((r+1:ℕ):ℝ)) := by
  apply actual_restricted_ground_ratio r E beta t (delta-eps)
  have hh := hcover.trans (restricted_sum_bound I m ((r+1:ℕ):ℝ) (-beta*Real.log 2) delta eps (by positivity) hcard hm)
  calc
    _ ≤ Real.exp (((r+1:ℕ):ℝ)*(-beta*Real.log 2-delta+eps)) := hh
    _ = _ := by congr 1; ring

/-- Restriction of the certified G44 divisor-count bound to any subfamily
of a fixed actual cancellation bucket. No independence approximation. -/
theorem actual_restricted_sector_bound (W : Finset (List ℕ))
    (r K d : ℕ) (hr : 0 < r) (hK : r < K) (hd : 0 < d) (beta u : ℝ)
    (hsub : W ⊆ CollatzFormal.GeneralG44.gcdBucket r K d)
    (hW : ∀ w ∈ W, w ∈ CollatzFormal.GeneralG44.fixedWords r K ∧
      CollatzFormal.GeneralG21.cancellation w = d) :
    CollatzFormal.GeneralG31.partition W beta (-u) ≤
      CollatzFormal.GeneralG44.prefactor r K *
        Real.exp ((r:ℝ)*CollatzFormal.GeneralG25.entropy (CollatzFormal.GeneralG43.slope r K) -
          CollatzFormal.GeneralG43.deletionCoeff (CollatzFormal.GeneralG43.slope r K)*Real.log (d:ℝ) -
          beta*(K:ℝ)*Real.log 2-u*(Real.log (CollatzFormal.GeneralG44.fixedGap r K:ℝ)-Real.log (d:ℝ))) := by
  classical
  let A := (r:ℝ)*CollatzFormal.GeneralG25.entropy (CollatzFormal.GeneralG43.slope r K) -
          CollatzFormal.GeneralG43.deletionCoeff (CollatzFormal.GeneralG43.slope r K)*Real.log (d:ℝ)
  let B := -beta*(K:ℝ)*Real.log 2-u*(Real.log (CollatzFormal.GeneralG44.fixedGap r K:ℝ)-Real.log (d:ℝ))
  have hcard : (W.card:ℝ) ≤ ((CollatzFormal.GeneralG44.gcdBucket r K d).card:ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hcount : (W.card:ℝ) ≤ CollatzFormal.GeneralG44.prefactor r K * Real.exp A :=
    hcard.trans (CollatzFormal.GeneralG44.actual_bucket_bound r K d hr hK hd)
  have hwgt : ∀ w ∈ W, CollatzFormal.GeneralG31.weight beta (-u) w = Real.exp B := by
    intro w hw
    obtain ⟨hwf, hwd⟩ := hW w hw
    have htotal := ((CollatzFormal.GeneralG44.fixedWords_mem r K w).mp hwf).2.1
    have hlog := CollatzFormal.GeneralG47.actual_log_denominator r K (by omega) w hwf
    rw [hwd] at hlog
    unfold CollatzFormal.GeneralG31.weight B
    rw [htotal, hlog]
    first | rfl | rw [← Real.exp_add]; congr 1; ring | congr 1; ring
  unfold CollatzFormal.GeneralG31.partition
  calc
    _ = ∑ w ∈ W, Real.exp B := Finset.sum_congr rfl hwgt
    _ = (W.card:ℝ)*Real.exp B := by simp
    _ ≤ (CollatzFormal.GeneralG44.prefactor r K * Real.exp A)*Real.exp B :=
      mul_le_mul_of_nonneg_right hcount (Real.exp_nonneg _)
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 1
      congr 1
      unfold A B
      ring

end CollatzFormal.GeneralG86

#print axioms CollatzFormal.GeneralG86.restricted_sum_bound
#print axioms CollatzFormal.GeneralG86.actual_ground_partition_lower
#print axioms CollatzFormal.GeneralG86.actual_restricted_ground_ratio
#print axioms CollatzFormal.GeneralG86.actual_restricted_bucket_ratio

#print axioms CollatzFormal.GeneralG86.actual_restricted_sector_bound
