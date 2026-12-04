import CollatzFormal.GeneralG78SurvivorPositiveLower

namespace CollatzFormal.GeneralG79
open CollatzFormal.GeneralG25 CollatzFormal.GeneralG44 CollatzFormal.GeneralG47
open CollatzFormal.GeneralG54 CollatzFormal.GeneralG57 CollatzFormal.GeneralG63
open CollatzFormal.GeneralG65 CollatzFormal.GeneralG66 CollatzFormal.GeneralG67
open CollatzFormal.GeneralG74 CollatzFormal.GeneralG75 CollatzFormal.GeneralG76
open CollatzFormal.GeneralG77 CollatzFormal.GeneralG78

theorem survivor_attractive_finite_lower (r d : ℕ) (hd : 0 < d) (beta u : ℝ) (hb : 0 < beta) (hu : 0 ≤ u)
    (had : ((r+1+d:ℕ):ℝ)*Real.log 2 ≤ ((r+1:ℕ):ℝ)*Real.log 3) :
    fluid beta (-u) (CollatzFormal.GeneralG43.slope (r+1) (r+1+d))-
      (Real.log ((r+1+d+1:ℕ):ℝ)+Real.log (CollatzFormal.GeneralG43.slope (r+1) (r+1+d)))/((r+1:ℕ):ℝ) ≤
      scaledSurvivorPressure (r+1) beta (-u) := by
  let R : ℝ := (r+1:ℕ)
  let K : ℝ := (r+1+d:ℕ)
  let k := CollatzFormal.GeneralG43.slope (r+1) (r+1+d)
  have hR : 0 < R := by dsimp [R]; positivity
  have hrel : K=R*k := by dsimp [K,R,k,CollatzFormal.GeneralG43.slope]; field_simp <;> ring
  have hdom : 0 < beta-max (-u) 0 := by rw [max_eq_right (by linarith)]; simpa using hb
  have h := (actual_sector_lower_choose r d beta u hu).trans (sector_le_scaled_survivor (r+1) (r+1+d) (by omega) beta (-u) had)
  rw [← CollatzFormal.GeneralG53.fixedWords_card_choose r d] at h
  have hn : 0 < ((fixedWords (r+1) (r+1+d)).card:ℝ) := by exact_mod_cast fixedWords_card_pos_interior r d hd
  have hl := Real.log_le_log (mul_pos hn (Real.exp_pos _)) h
  rw [Real.log_mul hn.ne' (Real.exp_pos _).ne',Real.log_exp] at hl
  have hcomp := actual_log_composition_lower r d hd
  have hg := fixedGap_log_max_upper (r+1) (r+1+d) (by omega)
  change Real.log (fixedGap (r+1) (r+1+d):ℝ) ≤ max (R*Real.log 3) (K*Real.log 2) at hg
  have he : max (R*Real.log 3) (K*Real.log 2)=R*max (Real.log 3) (k*Real.log 2) := by
    rw [hrel]
    rcases le_total (Real.log 3) (k*Real.log 2) with hh | hh
    · rw [max_eq_right hh,max_eq_right (by nlinarith only [mul_le_mul_of_nonneg_left hh hR.le])]; ring
    · rw [max_eq_left hh,max_eq_left (by nlinarith only [mul_le_mul_of_nonneg_left hh hR.le])]
  rw [he] at hg
  have hgu := mul_le_mul_of_nonneg_left hg hu
  change fluid beta (-u) k-(Real.log ((r+1+d+1:ℕ):ℝ)+Real.log k)/R ≤ Real.log ((((r+1+1:ℕ):ℝ)*survivorPartition (r+1) beta (-u)))/R
  apply (le_div_iff₀ hR).2
  rw [sub_mul,div_mul_cancel₀ _ hR.ne']
  unfold fluid
  change Real.log ((fixedWords (r+1) (r+1+d)).card:ℝ)+(-beta*K*Real.log 2-u*Real.log (fixedGap (r+1) (r+1+d):ℝ)) ≤ _ at hl
  rw [hrel] at hl
  change R*entropy k-Real.log ((r+1+d+1:ℕ):ℝ)-Real.log k ≤ _ at hcomp
  nlinarith only [hl,hcomp,hgu]

theorem survivor_attractive_scaled_eventual (beta u k eps : ℝ) (hb : 0 < beta) (hu : 0 ≤ u) (hk : 1 < k) (had : k*Real.log 2 ≤ Real.log 3) (he : 0 < eps) :
    ∃ N : ℕ, ∀ r ≥ N, fluid beta (-u) k-eps ≤ scaledSurvivorPressure (r+1) beta (-u) := by
  let M := k+1
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hs := roundedSlope_tendsto k hk
  have hf := (fluid_continuousAt beta (-u) k hk).tendsto.comp hs
  obtain ⟨N1,hN1⟩ := Metric.tendsto_atTop.1 hs ((k-1)/2) (by linarith)
  obtain ⟨N2,hN2⟩ := Metric.tendsto_atTop.1 hf (eps/2) (by positivity)
  obtain ⟨N3,hN3⟩ := fluid_log_budget M 0 (eps/2) hM (by positivity)
  refine ⟨max (max N1 N2) N3,?_⟩
  intro r hr
  have h1 := hN1 r ((le_max_left _ _).trans ((le_max_left _ _).trans hr))
  have h2 := hN2 r ((le_max_right _ _).trans ((le_max_left _ _).trans hr))
  rw [Real.dist_eq,abs_lt] at h1 h2
  have hk' : 1 < roundedSlope k r := by linarith only [h1.1,hk]
  have hkm : roundedSlope k r ≤ M := by dsimp [M]; linarith only [(roundedSlope_error k hk r).1]
  have hd : 0 < roundedDefect k r := by
    by_contra hn
    have hz : roundedDefect k r=0 := by omega
    have hR : (r:ℝ)+1 ≠ 0 := by positivity
    have hs1 : roundedSlope k r=1 := by simp [roundedSlope,CollatzFormal.GeneralG43.slope,hz,hR]
    linarith only [hs1,hk']
  have h3 := hN3 r (roundedDefect k r) ((le_max_right _ _).trans hr) (by exact show 0 < roundedSlope k r by linarith) hkm
  have h4 := survivor_attractive_finite_lower r (roundedDefect k r) hd beta u hb hu (rounded_admissible k hk had r)
  let R : ℝ := (r+1:ℕ)
  let A : ℝ := ((r+1+roundedDefect k r+1:ℕ):ℝ)
  let x := roundedSlope k r
  have hA : 0 < A := by dsimp [A]; positivity
  have hx : 0 < x := by dsimp [x]; linarith
  have hlog : Real.log A+Real.log x ≤ Real.log (2*A*x) := by
    rw [Real.log_mul (by positivity : 2*A ≠ 0) hx.ne',Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hA.ne']
    linarith only [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  change Real.log (2*A*x)+0*Real.log 2 ≤ eps/2*R at h3
  have hsml : (Real.log A+Real.log x)/R ≤ eps/2 := (div_le_iff₀ (by dsimp [R]; positivity)).2 (by linarith only [hlog,h3])
  change fluid beta (-u) x-(Real.log A+Real.log x)/R ≤ scaledSurvivorPressure (r+1) beta (-u) at h4
  have h2' : -(eps/2) < fluid beta (-u) x-fluid beta (-u) k := h2.1
  linarith only [h2',hsml,h4]

theorem survivor_attractive_fluid_eventual (beta u k eps : ℝ) (hb : 0 < beta) (hu : 0 ≤ u)
    (hk : 1 < k) (had : k*Real.log 2 ≤ Real.log 3) (he : 0 < eps) :
    ∃ N : ℕ, ∀ r ≥ N, fluid beta (-u) k-eps ≤ survivorPressure (r+1) beta (-u) := by
  obtain ⟨N1,hN1⟩ := survivor_attractive_scaled_eventual beta u k (eps/2) hb hu hk had (by positivity)
  obtain ⟨N2,hN2⟩ := rotation_log_budget (eps/2) (by positivity)
  refine ⟨max N1 N2,?_⟩
  intro r hr
  have h1 := hN1 r ((le_max_left _ _).trans hr)
  rw [scaled_survivor_identity] at h1
  linarith only [h1,hN2 r ((le_max_right _ _).trans hr)]

theorem survivor_lower_eventual (beta t eps : ℝ) (hb : 0 < beta) (htb : t < beta) (he : 0 < eps) :
    ∃ N : ℕ, ∀ r ≥ N, survivorLimit beta t-eps ≤ survivorPressure (r+1) beta t := by
  obtain ⟨hk,had⟩ := survivorSlope_admissible beta hb
  have hfluid : ∃ N : ℕ, ∀ r ≥ N, survivorFluid beta t-eps ≤ survivorPressure (r+1) beta t := by
    by_cases ht : 0 ≤ t
    · exact survivor_positive_fluid_eventual beta t (survivorSlope beta) eps ht htb hk had he
    · have hu : 0 ≤ -t := by linarith
      have h := survivor_attractive_fluid_eventual beta (-t) (survivorSlope beta) eps hb hu hk had he
      rw [neg_neg] at h
      exact h
  obtain ⟨N,hN⟩ := hfluid
  refine ⟨N,?_⟩
  intro r hr
  unfold survivorLimit
  rcases le_total (-beta*Real.log 2) (survivorFluid beta t) with h | h
  · rw [max_eq_right h]
    exact hN r hr
  · rw [max_eq_left h]
    linarith only [survivor_ground_pressure r beta t,he]

/-- Actual finite-alphabet-at-each-depth survivor pressure. The gap input is
explicit and is needed only on the attractive upper-bound branch. -/
theorem survivor_pressure_limit (hgap : LogarithmicGapInput) (beta t : ℝ)
    (hb : 0 < beta) (htb : t < beta) :
    Filter.Tendsto (fun r : ℕ => survivorPressure (r+1) beta t) Filter.atTop (nhds (survivorLimit beta t)) := by
  apply Metric.tendsto_atTop.2
  intro eps he
  obtain ⟨N1,hN1⟩ := survivor_lower_eventual beta t (eps/2) hb htb (by positivity)
  obtain ⟨N2,hN2⟩ := survivor_upper_eventual hgap beta t (eps/2) hb (by positivity)
  refine ⟨max N1 N2,?_⟩
  intro r hr
  have hlo := hN1 r ((le_max_left _ _).trans hr)
  have hhi := hN2 r ((le_max_right _ _).trans hr)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [hlo,hhi,he]


theorem survivor_positive_pressure_limit (beta t : ℝ) (ht : 0 ≤ t) (hb : t < beta) :
    Filter.Tendsto (fun r : ℕ => survivorPressure (r+1) beta t) Filter.atTop
      (nhds (survivorFluid beta 0+t*Real.log 3)) := by
  have hb' : 0 < beta := by linarith
  rw [← survivor_positive_formula beta t hb' ht]
  apply Metric.tendsto_atTop.2
  intro eps he
  obtain ⟨N1,hN1⟩ := survivor_lower_eventual beta t (eps/2) hb' hb (by positivity)
  obtain ⟨N2,hN2⟩ := survivor_positive_upper_eventual beta t (eps/2) hb' ht (by positivity)
  refine ⟨max N1 N2,?_⟩
  intro r hr
  have hlo := hN1 r ((le_max_left _ _).trans hr)
  have hhi := hN2 r ((le_max_right _ _).trans hr)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [hlo,hhi,he]

theorem survivor_attractive_pressure_limit (hgap : LogarithmicGapInput) (beta u : ℝ) (hb : 0 < beta) (hu : 0 ≤ u) :
    Filter.Tendsto (fun r : ℕ => survivorPressure (r+1) beta (-u)) Filter.atTop
      (nhds (max (-beta*Real.log 2) (survivorFluid beta 0-u*Real.log 3))) := by
  rw [← survivor_attractive_formula beta u hb]
  exact survivor_pressure_limit hgap beta (-u) hb (by linarith)

end CollatzFormal.GeneralG79

#print axioms CollatzFormal.GeneralG79.survivor_attractive_finite_lower
#print axioms CollatzFormal.GeneralG79.survivor_attractive_scaled_eventual
#print axioms CollatzFormal.GeneralG79.survivor_attractive_fluid_eventual
#print axioms CollatzFormal.GeneralG79.survivor_lower_eventual
#print axioms CollatzFormal.GeneralG79.survivor_pressure_limit
#print axioms CollatzFormal.GeneralG79.survivor_positive_pressure_limit
#print axioms CollatzFormal.GeneralG79.survivor_attractive_pressure_limit
