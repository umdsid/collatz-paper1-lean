import CollatzFormal.GeneralG70AttractiveVariational

namespace CollatzFormal.GeneralG71
open CollatzFormal.GeneralG25 CollatzFormal.GeneralG44 CollatzFormal.GeneralG47
open CollatzFormal.GeneralG54 CollatzFormal.GeneralG57 CollatzFormal.GeneralG62
open CollatzFormal.GeneralG63 CollatzFormal.GeneralG65 CollatzFormal.GeneralG66 CollatzFormal.GeneralG70

theorem attractive_ground_lower (r : ℕ) (beta u : ℝ) (hb : 0 < beta) (hu : 0 ≤ u) :
    -beta*Real.log 2 ≤ fullPressure (r+1) beta (-u) := by
  have hd : 0 < beta-max (-u) 0 := by rw [max_eq_right (by linarith)]; simpa using hb
  have h := Real.log_le_log (Real.exp_pos _) (full_ground_lower r beta (-u) hd)
  rw [Real.log_exp] at h
  unfold fullPressure
  apply (le_div_iff₀ (by positivity : 0 < ((r+1:ℕ):ℝ))).2
  nlinarith only [h]

theorem attractive_fluid_finite_lower (r d : ℕ) (hd : 0 < d) (beta u : ℝ) (hb : 0 < beta) (hu : 0 ≤ u) :
    fluid beta (-u) (CollatzFormal.GeneralG43.slope (r+1) (r+1+d))-
      (Real.log ((r+1+d+1:ℕ):ℝ)+Real.log (CollatzFormal.GeneralG43.slope (r+1) (r+1+d)))/((r+1:ℕ):ℝ) ≤
      fullPressure (r+1) beta (-u) := by
  let R : ℝ := (r+1:ℕ)
  let K : ℝ := (r+1+d:ℕ)
  let k := CollatzFormal.GeneralG43.slope (r+1) (r+1+d)
  have hR : 0 < R := by dsimp [R]; positivity
  have hrel : K=R*k := by dsimp [K,R,k,CollatzFormal.GeneralG43.slope]; field_simp <;> ring
  have hdom : 0 < beta-max (-u) 0 := by rw [max_eq_right (by linarith)]; simpa using hb
  have h := (actual_sector_lower_choose r d beta u hu).trans (sector_le_full (r+1) (r+1+d) (by omega) beta (-u) hdom)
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
  change fluid beta (-u) k-(Real.log ((r+1+d+1:ℕ):ℝ)+Real.log k)/R ≤ Real.log (fullPartition (r+1) beta (-u))/R
  apply (le_div_iff₀ hR).2
  rw [sub_mul,div_mul_cancel₀ _ hR.ne']
  unfold fluid
  change Real.log ((fixedWords (r+1) (r+1+d)).card:ℝ)+(-beta*K*Real.log 2-u*Real.log (fixedGap (r+1) (r+1+d):ℝ)) ≤ _ at hl
  rw [hrel] at hl
  change R*entropy k-Real.log ((r+1+d+1:ℕ):ℝ)-Real.log k ≤ _ at hcomp
  nlinarith only [hl,hcomp,hgu]

theorem attractive_interior_eventual (beta u k eps : ℝ) (hb : 0 < beta) (hu : 0 ≤ u) (hk : 1 < k) (he : 0 < eps) :
    ∃ N : ℕ, ∀ r ≥ N, fluid beta (-u) k-eps ≤ fullPressure (r+1) beta (-u) := by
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
  have h4 := attractive_fluid_finite_lower r (roundedDefect k r) hd beta u hb hu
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
  change fluid beta (-u) x-(Real.log A+Real.log x)/R ≤ fullPressure (r+1) beta (-u) at h4
  have h2' : -(eps/2) < fluid beta (-u) x-fluid beta (-u) k := h2.1
  linarith only [h2',hsml,h4]

theorem attractive_lower_eventual (beta u eps : ℝ) (hb : 0 < beta) (hu : 0 ≤ u) (he : 0 < eps) :
    ∃ N : ℕ, ∀ r ≥ N, attractivePressure beta u-eps ≤ fullPressure (r+1) beta (-u) := by
  have hex : ∃ x ∈ attractiveRates beta u, attractivePressure beta u-eps/2 < x := by
    by_contra hn
    push_neg at hn
    have h := csSup_le (show (attractiveRates beta u).Nonempty from ⟨-beta*Real.log 2,Or.inl rfl⟩) hn
    change attractivePressure beta u ≤ attractivePressure beta u-eps/2 at h
    linarith only [h,he]
  obtain ⟨x,hx,hx'⟩ := hex
  change x = -beta*Real.log 2 ∨ ∃ k : ℝ, 1 < k ∧ x=fluid beta (-u) k at hx
  rcases hx with rfl | ⟨k,hk,rfl⟩
  · exact ⟨0,fun r _ => by linarith only [attractive_ground_lower r beta u hb hu,hx',he]⟩
  · obtain ⟨N,hN⟩ := attractive_interior_eventual beta u k (eps/2) hb hu hk (by positivity)
    exact ⟨N,fun r hr => by linarith only [hN r hr,hx',he]⟩

end CollatzFormal.GeneralG71

#print axioms CollatzFormal.GeneralG71.attractive_ground_lower
#print axioms CollatzFormal.GeneralG71.attractive_fluid_finite_lower
#print axioms CollatzFormal.GeneralG71.attractive_interior_eventual
#print axioms CollatzFormal.GeneralG71.attractive_lower_eventual
