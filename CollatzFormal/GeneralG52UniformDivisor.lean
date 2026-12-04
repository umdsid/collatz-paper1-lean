import CollatzFormal.GeneralG51DivisorProduct

open scoped BigOperators
namespace CollatzFormal.GeneralG52
open CollatzFormal.GeneralG51

/-- Explicit subpower divisor bound, uniform in N. No asymptotic divisor
estimate is assumed. The constant is deliberately not optimized. -/
theorem divisor_card_power_bound (N J : ℕ) (hN : N ≠ 0) (hJ : 0<J) :
    N.divisors.card^J ≤ (J^J)^(2^J)*N := by
  classical
  let S := N.factorization.support
  let f : ℕ → ℕ := fun p => if p<2^J then J^J else 1
  have hlocal : ∀ p ∈ S, (N.factorization p+1)^J ≤ f p*p^(N.factorization p) := by
    intro p hp
    have hp' : p ∈ N.primeFactors := by simpa [S] using hp
    have hp2 : 2≤p := (Nat.prime_of_mem_primeFactors hp').two_le
    by_cases h : p<2^J
    · simpa [f,h] using small_prime_power_bound J p (N.factorization p) hJ hp2
    · simpa [f,h] using large_prime_power_bound J p (N.factorization p) (by omega)
  have hc : (S.filter (fun p => p<2^J)).card ≤ 2^J := by
    have hsub : S.filter (fun p => p<2^J) ⊆ Finset.range (2^J) := by
      intro p hp
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    simpa using Finset.card_le_card hsub
  have hf : ∏ p ∈ S, f p ≤ (J^J)^(2^J) := by
    have he : (∏ p ∈ S, f p) = ∏ _p ∈ S.filter (fun p => p<2^J), J^J := by
      rw [Finset.prod_filter]
    rw [he, Finset.prod_const]
    exact Nat.pow_le_pow_right (by positivity) hc
  have hprod : ∏ p ∈ S, (N.factorization p+1)^J ≤ ∏ p ∈ S, f p*p^(N.factorization p) := by
    exact Finset.prod_le_prod' hlocal
  calc
    _ = ∏ p ∈ S, (N.factorization p+1)^J := by rw [divisor_card_product N hN, Finset.prod_pow]
    _ ≤ _ := hprod
    _ = (∏ p ∈ S, f p)*N := by rw [Finset.prod_mul_distrib]; congr 1; exact prime_power_product N hN
    _ ≤ _ := Nat.mul_le_mul_right N hf

/-- Explicit logarithmic form used before taking the thermodynamic limit. -/
theorem divisor_log_bound (N J : ℕ) (hN : N ≠ 0) (hJ : 0<J) :
    (J:ℝ)*Real.log (N.divisors.card:ℝ) ≤
      (2^J:ℕ)*((J:ℝ)*Real.log (J:ℝ))+Real.log (N:ℝ) := by
  have hcard : 0<N.divisors.card := Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hN⟩⟩
  have hc : 0<(N.divisors.card:ℝ) := by exact_mod_cast hcard
  have hj : 0<(J:ℝ) := by exact_mod_cast hJ
  have hn : 0<(N:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hN)
  have h : (N.divisors.card:ℝ)^J ≤ ((J:ℝ)^J)^(2^J:ℕ)*(N:ℝ) := by
    exact_mod_cast divisor_card_power_bound N J hN hJ
  have hl := Real.log_le_log (pow_pos hc J) h
  rw [Real.log_mul (by positivity) hn.ne', Real.log_pow, Real.log_pow, Real.log_pow] at hl
  exact hl

end CollatzFormal.GeneralG52

#print axioms CollatzFormal.GeneralG52.divisor_card_power_bound
#print axioms CollatzFormal.GeneralG52.divisor_log_bound
