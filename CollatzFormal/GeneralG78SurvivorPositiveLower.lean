import CollatzFormal.GeneralG77SurvivorUpper

namespace CollatzFormal.GeneralG78
open CollatzFormal.GeneralG25 CollatzFormal.GeneralG44 CollatzFormal.GeneralG47
open CollatzFormal.GeneralG59 CollatzFormal.GeneralG61 CollatzFormal.GeneralG63
open CollatzFormal.GeneralG65 CollatzFormal.GeneralG66 CollatzFormal.GeneralG74
open CollatzFormal.GeneralG75 CollatzFormal.GeneralG76

theorem rounded_admissible (k : ℝ) (hk : 1 < k) (had : k*Real.log 2 ≤ Real.log 3) (r : ℕ) :
    ((r+1+roundedDefect k r:ℕ):ℝ)*Real.log 2 ≤ ((r+1:ℕ):ℝ)*Real.log 3 := by
  let R : ℝ := (r+1:ℕ)
  have hR : 0 < R := by dsimp [R]; positivity
  have hrel : ((r+1+roundedDefect k r:ℕ):ℝ)=R*roundedSlope k r := by
    dsimp [R,roundedSlope,CollatzFormal.GeneralG43.slope]
    field_simp [show ((r+1:ℕ):ℝ) ≠ 0 by positivity] <;> ring
  have h := mul_le_mul_of_nonneg_right (sub_nonneg.mp (roundedSlope_error k hk r).1) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have h' := mul_le_mul_of_nonneg_left (h.trans had) hR.le
  rw [hrel]
  nlinarith only [h']

theorem survivor_positive_finite_lower (r d : ℕ) (hd : 0 < d) (beta t eta : ℝ)
    (ht : 0 ≤ t) (hb : t < beta)
    (herr : cancellationError (r+1) (r+1+d) (eta*((r+1:ℕ):ℝ)) ≤ 1/2)
    (had : ((r+1+d:ℕ):ℝ)*Real.log 2 ≤ ((r+1:ℕ):ℝ)*Real.log 3)
    (hgap : Real.log 2 ≤ |((r+1:ℕ):ℝ)*Real.log 3-((r+1+d:ℕ):ℝ)*Real.log 2|) :
    fluid beta t (CollatzFormal.GeneralG43.slope (r+1) (r+1+d)) - t*eta -
      (Real.log (2*((r+1+d+1:ℕ):ℝ)*CollatzFormal.GeneralG43.slope (r+1) (r+1+d))+t*Real.log 2)/((r+1:ℕ):ℝ)
        ≤ scaledSurvivorPressure (r+1) beta t := by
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
    (sector_le_scaled_survivor (r+1) (r+1+d) (by omega) beta t had)
  change Real.exp (R*entropy k)/D * Real.exp (-beta*K*Real.log 2+t*(Real.log (fixedGap (r+1) (r+1+d):ℝ)-eta*R)) ≤ (((r+1+1:ℕ):ℝ)*survivorPartition (r+1) beta t) at h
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
  change fluid beta t k-t*eta-(Real.log D+t*Real.log 2)/R ≤ Real.log ((((r+1+1:ℕ):ℝ)*survivorPartition (r+1) beta t))/R
  apply (le_div_iff₀ hR).2
  rw [sub_mul,div_mul_cancel₀ _ hR.ne']
  unfold fluid
  rw [hrel] at hl
  nlinarith only [hl,htg]

theorem eventual_survivor_positive_lower (a M delta beta t eps : ℝ) (ha : 1 < a) (hM : a ≤ M)
    (hdelta : 0 < delta) (ht : 0 ≤ t) (hb : t < beta) (he : 0 < eps) :
    ∃ N : ℕ, ∀ r d : ℕ, N ≤ r → 0 < d →
      a ≤ CollatzFormal.GeneralG43.slope (r+1) (r+1+d) →
      CollatzFormal.GeneralG43.slope (r+1) (r+1+d) ≤ M →
      delta ≤ |Real.log 3-CollatzFormal.GeneralG43.slope (r+1) (r+1+d)*Real.log 2| →
      ((r+1+d:ℕ):ℝ)*Real.log 2 ≤ ((r+1:ℕ):ℝ)*Real.log 3 →
      fluid beta t (CollatzFormal.GeneralG43.slope (r+1) (r+1+d))-eps ≤ scaledSurvivorPressure (r+1) beta t := by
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
  intro r d hr hd hak hkM hsep had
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
  have hlo := survivor_positive_finite_lower r d hd beta t eta ht hb (hC.trans hsmall) had hgap
  change fluid beta t k-eps ≤ scaledSurvivorPressure (r+1) beta t
  linarith only [hlo,hlog',hhalf]

theorem survivor_off_resonant_scaled_eventual (beta t k eps : ℝ) (ht : 0 ≤ t) (hb : t < beta)
    (hk : 1 < k) (had : k*Real.log 2 ≤ Real.log 3) (hsep : Real.log 3 ≠ k*Real.log 2) (he : 0 < eps) :
    ∃ N : ℕ, ∀ r ≥ N, fluid beta t k-eps ≤ scaledSurvivorPressure (r+1) beta t := by
  let a := (1+k)/2
  let M := k+1
  let delta := |Real.log 3-k*Real.log 2|/2
  have ha : 1 < a := by dsimp [a]; linarith
  have hM : a ≤ M := by dsimp [a,M]; linarith
  have hdelta : 0 < delta := by dsimp [delta]; exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hsep)) (by norm_num)
  have hs := roundedSlope_tendsto k hk
  have hf := (fluid_continuousAt beta t k hk).tendsto.comp hs
  have hgapcont : Continuous (fun x : ℝ => |Real.log 3-x*Real.log 2|) := by fun_prop
  have hg := hgapcont.continuousAt.tendsto.comp hs
  obtain ⟨N1,hN1⟩ := Metric.tendsto_atTop.1 hs ((k-1)/2) (by linarith)
  obtain ⟨N2,hN2⟩ := Metric.tendsto_atTop.1 hs 1 (by norm_num)
  obtain ⟨N3,hN3⟩ := Metric.tendsto_atTop.1 hf (eps/2) (by positivity)
  obtain ⟨N4,hN4⟩ := Metric.tendsto_atTop.1 hg delta hdelta
  obtain ⟨N5,hN5⟩ := eventual_survivor_positive_lower a M delta beta t (eps/2) ha hM hdelta ht hb (by positivity)
  refine ⟨max (max (max N1 N2) (max N3 N4)) N5,?_⟩
  intro r hr
  have h12 := (le_max_left (max N1 N2) (max N3 N4)).trans ((le_max_left _ _).trans hr)
  have h34 := (le_max_right (max N1 N2) (max N3 N4)).trans ((le_max_left _ _).trans hr)
  have h1 := hN1 r ((le_max_left _ _).trans h12)
  have h2 := hN2 r ((le_max_right _ _).trans h12)
  have h3 := hN3 r ((le_max_left _ _).trans h34)
  have h4 := hN4 r ((le_max_right _ _).trans h34)
  rw [Real.dist_eq,abs_lt] at h1 h2 h3 h4
  have hak : a ≤ roundedSlope k r := by dsimp [a]; linarith only [h1.1]
  have hkM : roundedSlope k r ≤ M := by dsimp [M]; linarith only [h2.2]
  have hds : delta ≤ |Real.log 3-roundedSlope k r*Real.log 2| := by dsimp [delta] at h4 ⊢; linarith only [h4.1]
  have hd : 0 < roundedDefect k r := by
    by_contra hn
    have hzero : roundedDefect k r=0 := by omega
    have hz : roundedSlope k r=1 := by
      have hR : (r:ℝ)+1 ≠ 0 := by positivity
      simp [roundedSlope,CollatzFormal.GeneralG43.slope,hzero,hR]
    linarith only [ha,hak,hz]
  have h := hN5 r (roundedDefect k r) ((le_max_right _ _).trans hr) hd hak hkM hds (rounded_admissible k hk had r)
  change fluid beta t (roundedSlope k r)-eps/2 ≤ scaledSurvivorPressure (r+1) beta t at h
  have h3' : -(eps/2) < fluid beta t (roundedSlope k r) - fluid beta t k := h3.1
  linarith only [h,h3']

/-- Approach resonance from below: all approximating sectors remain admissible. -/
theorem survivor_positive_scaled_eventual (beta t k eps : ℝ) (ht : 0 ≤ t) (hb : t < beta)
    (hk : 1 < k) (had : k*Real.log 2 ≤ Real.log 3) (he : 0 < eps) :
    ∃ N : ℕ, ∀ r ≥ N, fluid beta t k-eps ≤ scaledSurvivorPressure (r+1) beta t := by
  by_cases h : Real.log 3 = k*Real.log 2
  · obtain ⟨d,hd,hnear⟩ := Metric.continuousAt_iff.1 (fluid_continuousAt beta t k hk) (eps/2) (by positivity)
    let a := min (d/2) ((k-1)/2)
    have ha : 0 < a := lt_min (by positivity) (by linarith)
    have hak : a ≤ (k-1)/2 := min_le_right _ _
    have had' : a ≤ d/2 := min_le_left _ _
    let k' := k-a
    have hk' : 1 < k' := by dsimp [k']; linarith only [hak,hk]
    have hn : dist k' k < d := by
      rw [Real.dist_eq]
      dsimp [k']
      rw [abs_of_nonpos (by linarith : k-a-k ≤ 0)]
      linarith only [had',hd]
    have hg : k'*Real.log 2 < Real.log 3 := by
      dsimp [k']
      nlinarith only [h,mul_pos ha (Real.log_pos (by norm_num : (1:ℝ) < 2))]
    have hf := hnear hn
    rw [Real.dist_eq,abs_lt] at hf
    obtain ⟨N,hN⟩ := survivor_off_resonant_scaled_eventual beta t k' (eps/2) ht hb hk' hg.le hg.ne' (by positivity)
    refine ⟨N,?_⟩
    intro r hr
    linarith only [hN r hr,hf.1]
  · exact survivor_off_resonant_scaled_eventual beta t k eps ht hb hk had h he

theorem survivor_positive_fluid_eventual (beta t k eps : ℝ) (ht : 0 ≤ t) (hb : t < beta)
    (hk : 1 < k) (had : k*Real.log 2 ≤ Real.log 3) (he : 0 < eps) :
    ∃ N : ℕ, ∀ r ≥ N, fluid beta t k-eps ≤ survivorPressure (r+1) beta t := by
  obtain ⟨N1,hN1⟩ := survivor_positive_scaled_eventual beta t k (eps/2) ht hb hk had (by positivity)
  obtain ⟨N2,hN2⟩ := rotation_log_budget (eps/2) (by positivity)
  refine ⟨max N1 N2,?_⟩
  intro r hr
  have h1 := hN1 r ((le_max_left _ _).trans hr)
  rw [scaled_survivor_identity] at h1
  linarith only [h1,hN2 r ((le_max_right _ _).trans hr)]

end CollatzFormal.GeneralG78

#print axioms CollatzFormal.GeneralG78.rounded_admissible
#print axioms CollatzFormal.GeneralG78.survivor_positive_finite_lower
#print axioms CollatzFormal.GeneralG78.eventual_survivor_positive_lower
#print axioms CollatzFormal.GeneralG78.survivor_off_resonant_scaled_eventual
#print axioms CollatzFormal.GeneralG78.survivor_positive_scaled_eventual
#print axioms CollatzFormal.GeneralG78.survivor_positive_fluid_eventual
