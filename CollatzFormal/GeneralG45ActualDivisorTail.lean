import CollatzFormal.GeneralG44ActualGcdBuckets

open scoped BigOperators
namespace CollatzFormal.GeneralG45
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG21 CollatzFormal.GeneralG25
open CollatzFormal.GeneralG43 CollatzFormal.GeneralG44

noncomputable def tailDivisors (r K : ℕ) (b : ℝ) : Finset ℕ := by
  classical
  exact (fixedGap r K).divisors.filter (fun d => b ≤ Real.log (d:ℝ))

theorem tail_covered (r K : ℕ) (hK : 0<K) (b : ℝ) :
    gcdTail r K b ⊆ (tailDivisors r K b).biUnion (gcdBucket r K) := by
  classical
  intro w hw
  have hm := Finset.mem_filter.mp hw
  apply Finset.mem_biUnion.mpr
  refine ⟨cancellation w,?_,?_⟩
  · exact Finset.mem_filter.mpr ⟨cancellation_divisor r K hK w hm.1,hm.2⟩
  · exact Finset.mem_filter.mpr ⟨hm.1,rfl⟩

theorem positive_divisor (r K d : ℕ) (hd : d ∈ (fixedGap r K).divisors) : 0<d := by
  obtain ⟨hdiv,hne⟩ := Nat.mem_divisors.mp hd
  by_contra hz
  have he : d=0 := by omega
  subst d
  obtain ⟨a,ha⟩ := hdiv
  simp at ha
  exact hne ha

/-- Actual tail bound with the exact divisor cardinality. No tail estimate is
assumed; only the eventual asymptotics of the displayed divisor factor remain. -/
theorem actual_gcd_tail (r K : ℕ) (hr : 0<r) (hK : r<K) (b : ℝ) :
    ((gcdTail r K b).card:ℝ) ≤
      ((fixedGap r K).divisors.card:ℝ)*prefactor r K*
      Real.exp ((r:ℝ)*entropy (slope r K)-deletionCoeff (slope r K)*b) := by
  classical
  let D := tailDivisors r K b
  let E := Real.exp ((r:ℝ)*entropy (slope r K)-deletionCoeff (slope r K)*b)
  have hk : 1<slope r K := by
    unfold CollatzFormal.GeneralG43.slope
    apply (lt_div_iff₀ (by exact_mod_cast hr : 0<(r:ℝ))).2
    simpa using (show (r:ℝ)<(K:ℝ) by exact_mod_cast hK)
  have hc := (deletionCoeff_bounds (slope r K) hk).1
  have hp : 0≤prefactor r K := by unfold prefactor; positivity
  have hcover : (gcdTail r K b).card ≤ ∑ d ∈ D, (gcdBucket r K d).card :=
    (Finset.card_le_card (tail_covered r K (by omega) b)).trans Finset.card_biUnion_le
  have hcover' : ((gcdTail r K b).card:ℝ) ≤ ∑ d ∈ D, ((gcdBucket r K d).card:ℝ) := by exact_mod_cast hcover
  have hcard : D.card ≤ (fixedGap r K).divisors.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hcard' : (D.card:ℝ) ≤ ((fixedGap r K).divisors.card:ℝ) := by exact_mod_cast hcard
  calc
    _ ≤ ∑ d ∈ D, ((gcdBucket r K d).card:ℝ) := hcover'
    _ ≤ ∑ _d ∈ D, prefactor r K * E := by
      apply Finset.sum_le_sum
      intro d hd
      have hd' : d ∈ (fixedGap r K).divisors ∧ b ≤ Real.log (d:ℝ) := Finset.mem_filter.mp hd
      apply (actual_bucket_bound r K d hr hK (positive_divisor r K d hd'.1)).trans
      apply mul_le_mul_of_nonneg_left _ hp
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_left hd'.2 hc
      linarith only [hh]
    _ = (D.card:ℝ)*(prefactor r K * E) := by simp [nsmul_eq_mul]
    _ ≤ ((fixedGap r K).divisors.card:ℝ)*(prefactor r K * E) :=
      mul_le_mul_of_nonneg_right hcard' (mul_nonneg hp (Real.exp_nonneg _))
    _ = _ := by dsimp [E]; ring

end CollatzFormal.GeneralG45

#print axioms CollatzFormal.GeneralG45.tail_covered
#print axioms CollatzFormal.GeneralG45.positive_divisor
#print axioms CollatzFormal.GeneralG45.actual_gcd_tail
