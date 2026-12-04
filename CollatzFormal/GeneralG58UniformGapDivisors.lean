import CollatzFormal.GeneralG54ConcretePressureBounds

namespace CollatzFormal.GeneralG58
open CollatzFormal.GeneralG44 CollatzFormal.GeneralG52 CollatzFormal.GeneralG54

theorem fixedGap_add_upper (r K : ℕ) : fixedGap r K ≤ 3^r+2^K := by
  have h := Int.natAbs_add_le ((3:ℤ)^r) (-((2:ℤ)^K))
  simpa [fixedGap,sub_eq_add_neg] using h

theorem fixedGap_log_upper (r K : ℕ) (hK : 0 < K) :
    Real.log (fixedGap r K:ℝ) ≤ Real.log 2+(r:ℝ)*Real.log 3+(K:ℝ)*Real.log 2 := by
  have h3 : (1:ℝ) ≤ (3:ℝ)^r := one_le_pow₀ (by norm_num)
  have h2 : (1:ℝ) ≤ (2:ℝ)^K := one_le_pow₀ (by norm_num)
  have ha : (fixedGap r K:ℝ) ≤ (3:ℝ)^r+(2:ℝ)^K := by exact_mod_cast fixedGap_add_upper r K
  have hb : (3:ℝ)^r+(2:ℝ)^K ≤ 2*((3:ℝ)^r*(2:ℝ)^K) := by
    have h1 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (3:ℝ)^r by positivity)
    have h2' := mul_le_mul_of_nonneg_right h3 (show 0 ≤ (2:ℝ)^K by positivity)
    nlinarith only [h1,h2']
  have hl := Real.log_le_log (by exact_mod_cast fixed_gap_pos r K hK : 0 < (fixedGap r K:ℝ)) (ha.trans hb)
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow,Real.log_pow] at hl
  linarith only [hl]

/-- A uniform finite bound on actual divisor multiplicities at bounded slope. -/
theorem fixedGap_divisor_uniform_bound (r K J : ℕ) (hK : 0 < K) (hJ : 0 < J)
    (M : ℝ) (hM : (K:ℝ) ≤ M*(r:ℝ)) :
    Real.log ((fixedGap r K).divisors.card:ℝ) ≤
      (2^J:ℕ)*Real.log (J:ℝ) + (Real.log 2+(r:ℝ)*(Real.log 3+M*Real.log 2))/(J:ℝ) := by
  have hj : 0 < (J:ℝ) := by exact_mod_cast hJ
  have hl := divisor_log_bound (fixedGap r K) J (fixed_gap_pos r K hK).ne' hJ
  have hg := fixedGap_log_upper r K hK
  have hh := mul_le_mul_of_nonneg_right hM (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have hc : Real.log (fixedGap r K:ℝ) ≤ Real.log 2+(r:ℝ)*(Real.log 3+M*Real.log 2) := by
    nlinarith only [hg,hh]
  have he : Real.log ((fixedGap r K).divisors.card:ℝ) * (J:ℝ) ≤
    ((2^J:ℕ)*Real.log (J:ℝ) + (Real.log 2+(r:ℝ)*(Real.log 3+M*Real.log 2))/(J:ℝ))*(J:ℝ) := by
    rw [add_mul,div_mul_cancel₀ _ hj.ne']
    nlinarith only [hl,hc]
  by_contra hn
  exact (not_lt_of_ge he) (mul_lt_mul_of_pos_right (lt_of_not_ge hn) hj)

/-- Quantified subextensivity on actual bounded-slope sectors. -/
theorem fixedGap_divisor_subextensive (M : ℝ) (hM : 0 ≤ M) (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ N : ℕ, ∀ r K : ℕ, N ≤ r → 0 < K → (K:ℝ) ≤ M*(r:ℝ) →
      Real.log ((fixedGap r K).divisors.card:ℝ) ≤ epsilon*(r:ℝ) := by
  let C := Real.log 3+M*Real.log 2
  obtain ⟨J,hJ⟩ := exists_nat_gt (2*C/epsilon+1)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact add_nonneg (Real.log_nonneg (by norm_num)) (mul_nonneg hM (Real.log_nonneg (by norm_num)))
  have hJ0 : 0 < (J:ℝ) := by
    have h := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hC) he.le
    linarith
  have hj : 0 < J := by exact_mod_cast hJ0
  have hc : C/(J:ℝ) ≤ epsilon/2 := by
    apply (div_le_iff₀ hJ0).2
    have h := (div_lt_iff₀ he).mp (show 2*C/epsilon < (J:ℝ) by linarith)
    nlinarith only [h]
  let B := (2^J:ℕ)*Real.log (J:ℝ)+Real.log 2/(J:ℝ)
  obtain ⟨N,hN⟩ := exists_nat_gt (2*B/epsilon)
  refine ⟨N, ?_⟩
  intro r K hr hK hk
  have hr' : (N:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hb := (div_lt_iff₀ he).mp (hN.trans_le hr')
  have hm := mul_le_mul_of_nonneg_right hc (show 0 ≤ (r:ℝ) by positivity)
  have hu := fixedGap_divisor_uniform_bound r K J hK hj M hk
  change Real.log ((fixedGap r K).divisors.card:ℝ) ≤ (2^J:ℕ)*Real.log (J:ℝ)+(Real.log 2+(r:ℝ)*C)/(J:ℝ) at hu
  rw [add_div,mul_div_assoc] at hu
  change Real.log ((fixedGap r K).divisors.card:ℝ) ≤ epsilon*(r:ℝ)
  dsimp [B] at hb
  nlinarith only [hu,hb,hm]

end CollatzFormal.GeneralG58

#print axioms CollatzFormal.GeneralG58.fixedGap_add_upper
#print axioms CollatzFormal.GeneralG58.fixedGap_log_upper
#print axioms CollatzFormal.GeneralG58.fixedGap_divisor_uniform_bound
#print axioms CollatzFormal.GeneralG58.fixedGap_divisor_subextensive
