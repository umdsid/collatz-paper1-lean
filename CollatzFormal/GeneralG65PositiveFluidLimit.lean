import CollatzFormal.GeneralG64PositivePressureUpper

namespace CollatzFormal.GeneralG65
open CollatzFormal.GeneralG25 CollatzFormal.GeneralG44 CollatzFormal.GeneralG47
open CollatzFormal.GeneralG59 CollatzFormal.GeneralG61 CollatzFormal.GeneralG62
open CollatzFormal.GeneralG63 CollatzFormal.GeneralG64

noncomputable def fluid (beta t k : ℝ) : ℝ :=
  entropy k-beta*k*Real.log 2+t*max (Real.log 3) (k*Real.log 2)

theorem positive_fluid_finite_lower (r d : ℕ) (hd : 0 < d) (beta t eta : ℝ)
    (ht : 0 ≤ t) (hb : t < beta)
    (herr : cancellationError (r+1) (r+1+d) (eta*((r+1:ℕ):ℝ)) ≤ 1/2)
    (hgap : Real.log 2 ≤ |((r+1:ℕ):ℝ)*Real.log 3-((r+1+d:ℕ):ℝ)*Real.log 2|) :
    fluid beta t (CollatzFormal.GeneralG43.slope (r+1) (r+1+d)) - t*eta -
      (Real.log (2*((r+1+d+1:ℕ):ℝ)*CollatzFormal.GeneralG43.slope (r+1) (r+1+d))+t*Real.log 2)/((r+1:ℕ):ℝ)
        ≤ fullPressure (r+1) beta t := by
  let R : ℝ := (r+1:ℕ)
  let K : ℝ := (r+1+d:ℕ)
  let k := CollatzFormal.GeneralG43.slope (r+1) (r+1+d)
  let D := 2*((r+1+d+1:ℕ):ℝ)*k
  have hR : 0 < R := by dsimp [R]; positivity
  have hk : 0 < k := by dsimp [k,CollatzFormal.GeneralG43.slope]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hrel : K = R*k := by dsimp [K,R,k,CollatzFormal.GeneralG43.slope]; field_simp <;> ring
  have hdom : 0 < beta-max t 0 := by rw [max_eq_left ht]; linarith
  have h := (actual_positive_sector_half_lower r d hd beta t (eta*R) ht herr).trans
    (sector_le_full (r+1) (r+1+d) (by omega) beta t hdom)
  change Real.exp (R*entropy k)/D * Real.exp (-beta*K*Real.log 2+t*(Real.log (fixedGap (r+1) (r+1+d):ℝ)-eta*R)) ≤ fullPartition (r+1) beta t at h
  have hl := Real.log_le_log (mul_pos (div_pos (Real.exp_pos _) hD) (Real.exp_pos _)) h
  rw [Real.log_mul (div_pos (Real.exp_pos _) hD).ne' (Real.exp_pos _).ne',Real.log_div (Real.exp_pos _).ne' hD.ne',Real.log_exp,Real.log_exp] at hl
  have hg := fixedGap_log_off_resonance (r+1) (r+1+d) hgap
  change max (R*Real.log 3) (K*Real.log 2)-Real.log 2 ≤ Real.log (fixedGap (r+1) (r+1+d):ℝ) at hg
  have he : max (R*Real.log 3) (K*Real.log 2) = R*max (Real.log 3) (k*Real.log 2) := by
    rw [hrel]
    rcases le_total (Real.log 3) (k*Real.log 2) with hle | hle
    · rw [max_eq_right hle,max_eq_right (by nlinarith only [mul_le_mul_of_nonneg_left hle hR.le])]
      ring
    · rw [max_eq_left hle,max_eq_left (by nlinarith only [mul_le_mul_of_nonneg_left hle hR.le])]
  rw [he] at hg
  have htg := mul_le_mul_of_nonneg_left hg ht
  change fluid beta t k-t*eta-(Real.log D+t*Real.log 2)/R ≤ Real.log (fullPartition (r+1) beta t)/R
  apply (le_div_iff₀ hR).2
  rw [sub_mul,div_mul_cancel₀ _ hR.ne']
  unfold fluid
  rw [hrel] at hl
  nlinarith only [hl,htg]

/-- The polynomial prefactor in the actual fluid lower estimate is subextensive. -/
theorem fluid_log_budget (M t eps : ℝ) (hM : 1 ≤ M) (he : 0 < eps) :
    ∃ N : ℕ, ∀ r d : ℕ, N ≤ r →
      0 < CollatzFormal.GeneralG43.slope (r+1) (r+1+d) →
      CollatzFormal.GeneralG43.slope (r+1) (r+1+d) ≤ M →
      Real.log (2*((r+1+d+1:ℕ):ℝ)*CollatzFormal.GeneralG43.slope (r+1) (r+1+d))+t*Real.log 2 ≤ eps*((r+1:ℕ):ℝ) := by
  let C := 2*(M+1)*M
  have hMp : 0 < M := by linarith
  have hMp1 : 0 < M+1 := by linarith
  have hC : 0 < C := by dsimp [C]; positivity
  let a := eps/2
  have ha : 0 < a := by dsimp [a]; positivity
  let B := Real.log C-1-Real.log a+t*Real.log 2
  obtain ⟨N,hN⟩ := exists_nat_gt (B/a)
  refine ⟨N,?_⟩
  intro r d hr hk hkM
  let R : ℝ := (r+1:ℕ)
  let K : ℝ := (r+1+d:ℕ)
  let k := CollatzFormal.GeneralG43.slope (r+1) (r+1+d)
  have hR : 0 < R := by dsimp [R]; positivity
  have hR1 : 1 ≤ R := by dsimp [R]; push_cast; linarith
  have hK : 0 < K := by dsimp [K]; positivity
  have hrel : K = R*k := by dsimp [K,R,k,CollatzFormal.GeneralG43.slope]; field_simp <;> ring
  have hKM : K+1 ≤ (M+1)*R := by
    have h := mul_le_mul_of_nonneg_left hkM hR.le
    rw [← hrel] at h
    nlinarith only [h,hR1]
  have hD : 2*(K+1)*k ≤ C*R := by
    have h := mul_le_mul hKM hkM hk.le (mul_nonneg hMp1.le hR.le)
    dsimp [C]
    nlinarith only [h]
  have hl := Real.log_le_log (by positivity : 0 < 2*(K+1)*k) hD
  rw [Real.log_mul hC.ne' hR.ne'] at hl
  have hlin := log_linear_budget R a hR ha
  have hr' : (N:ℝ) ≤ R := by
    have hh : (N:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
    dsimp [R]; push_cast; linarith
  have hB := (div_lt_iff₀ ha).mp (hN.trans_le hr')
  have heq : ((r+1+d+1:ℕ):ℝ)=K+1 := by simp [K]
  rw [heq]
  change Real.log (2*(K+1)*k)+t*Real.log 2 ≤ eps*R
  dsimp [B] at hB
  dsimp [a] at hlin hB
  nlinarith only [hl,hlin,hB]

theorem eventual_positive_fluid_lower (a M delta beta t eps : ℝ) (ha : 1 < a) (hM : a ≤ M)
    (hdelta : 0 < delta) (ht : 0 ≤ t) (hb : t < beta) (he : 0 < eps) :
    ∃ N : ℕ, ∀ r d : ℕ, N ≤ r → 0 < d →
      a ≤ CollatzFormal.GeneralG43.slope (r+1) (r+1+d) →
      CollatzFormal.GeneralG43.slope (r+1) (r+1+d) ≤ M →
      delta ≤ |Real.log 3-CollatzFormal.GeneralG43.slope (r+1) (r+1+d)*Real.log 2| →
      fluid beta t (CollatzFormal.GeneralG43.slope (r+1) (r+1+d))-eps ≤ fullPressure (r+1) beta t := by
  let eta := eps/(2*(t+1))
  have heta : 0 < eta := by dsimp [eta]; positivity
  let c := interiorCoeff a M*eta/2
  have hc : 0 < c := by dsimp [c]; exact div_pos (mul_pos (interiorCoeff_pos a M ha hM) heta) (by norm_num)
  have hhalf : t*eta ≤ eps/2 := by
    dsimp [eta]
    have ht1 : 0 < 2*(t+1) := by positivity
    rw [← mul_div_assoc]
    apply (div_le_iff₀ ht1).2
    nlinarith
  obtain ⟨N1,hN1⟩ := interior_cancellation_exponential a M eta ha hM heta
  obtain ⟨N2,hN2⟩ := fluid_log_budget M t (eps/2) (by linarith) (by positivity)
  obtain ⟨N3,hN3⟩ := exists_nat_gt (Real.log 2/c)
  obtain ⟨N4,hN4⟩ := exists_nat_gt (Real.log 2/delta)
  refine ⟨max (max N1 N2) (max N3 N4),?_⟩
  intro r d hr hd hak hkM hsep
  let R : ℝ := (r+1:ℕ)
  let K : ℝ := (r+1+d:ℕ)
  let k := CollatzFormal.GeneralG43.slope (r+1) (r+1+d)
  have hR : 0 < R := by dsimp [R]; positivity
  have hr1 : N1 ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans hr)
  have hr2 : N2 ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans hr)
  have hr3 : N3 ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have hr4 : N4 ≤ r := (le_max_right _ _).trans ((le_max_right _ _).trans hr)
  have hr3' : (N3:ℝ) ≤ R := by
    have h : (N3:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr3
    dsimp [R]; push_cast; linarith
  have hr4' : (N4:ℝ) ≤ R := by
    have h : (N4:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr4
    dsimp [R]; push_cast; linarith
  have hrel : K=R*k := by dsimp [K,R,k,CollatzFormal.GeneralG43.slope]; field_simp <;> ring
  have hC := hN1 (r+1) (r+1+d) (by omega) (by omega) (by omega) hak hkM
  change cancellationError (r+1) (r+1+d) (eta*R) ≤ Real.exp (-c*R) at hC
  have hcR := (div_lt_iff₀ hc).mp (hN3.trans_le hr3')
  have hsmall : Real.exp (-c*R) ≤ 1/2 := by
    have h := Real.exp_le_exp.mpr (show -c*R ≤ -Real.log 2 by linarith)
    rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 2)] at h
    simpa using h
  have hgap : Real.log 2 ≤ |R*Real.log 3-K*Real.log 2| := by
    rw [hrel]
    have heq : R*Real.log 3-R*k*Real.log 2=R*(Real.log 3-k*Real.log 2) := by ring
    rw [heq,abs_mul,abs_of_nonneg hR.le]
    have h := (div_lt_iff₀ hdelta).mp (hN4.trans_le hr4')
    have h' := mul_le_mul_of_nonneg_left hsep hR.le
    nlinarith only [h,h']
  have hlog := hN2 r d hr2 (show 0 < k by linarith only [ha,hak]) hkM
  have hlog' := (div_le_iff₀ hR).2 hlog
  have hlo := positive_fluid_finite_lower r d hd beta t eta ht hb (hC.trans hsmall) hgap
  change fluid beta t k-eps ≤ fullPressure (r+1) beta t
  linarith only [hlo,hlog',hhalf]

end CollatzFormal.GeneralG65

#print axioms CollatzFormal.GeneralG65.positive_fluid_finite_lower
#print axioms CollatzFormal.GeneralG65.fluid_log_budget
#print axioms CollatzFormal.GeneralG65.eventual_positive_fluid_lower
