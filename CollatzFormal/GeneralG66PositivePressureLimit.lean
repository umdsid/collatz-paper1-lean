import CollatzFormal.GeneralG65PositiveFluidLimit

namespace CollatzFormal.GeneralG66
open CollatzFormal.GeneralG25 CollatzFormal.GeneralG62 CollatzFormal.GeneralG64
open CollatzFormal.GeneralG65

noncomputable def roundedDefect (k : ℝ) (r : ℕ) : ℕ := ⌊(k-1)*((r+1:ℕ):ℝ)⌋₊

noncomputable def roundedSlope (k : ℝ) (r : ℕ) : ℝ :=
  CollatzFormal.GeneralG43.slope (r+1) (r+1+roundedDefect k r)

theorem roundedSlope_error (k : ℝ) (hk : 1 < k) (r : ℕ) :
    0 ≤ k-roundedSlope k r ∧ k-roundedSlope k r < 1/((r+1:ℕ):ℝ) := by
  let R : ℝ := (r+1:ℕ)
  let d := roundedDefect k r
  have hR : 0 < R := by dsimp [R]; positivity
  have hx : 0 ≤ (k-1)*R := mul_nonneg (by linarith) hR.le
  have h1 : (d:ℝ) ≤ (k-1)*R := Nat.floor_le hx
  have h2 : (k-1)*R < (d:ℝ)+1 := Nat.lt_floor_add_one _
  have he : roundedSlope k r = (R+(d:ℝ))/R := by simp [roundedSlope,CollatzFormal.GeneralG43.slope,R,d]
  rw [he]
  constructor
  · apply sub_nonneg.mpr
    apply (div_le_iff₀ hR).2
    linarith only [h1]
  · have h3 : (k-(R+(d:ℝ))/R)*R < 1 := by
      rw [sub_mul,div_mul_cancel₀ _ hR.ne']
      linarith only [h2]
    exact (lt_div_iff₀ hR).2 h3

theorem roundedSlope_tendsto (k : ℝ) (hk : 1 < k) :
    Filter.Tendsto (roundedSlope k) Filter.atTop (nhds k) := by
  apply Metric.tendsto_atTop.2
  intro eps he
  obtain ⟨N,hN⟩ := exists_nat_gt (1/eps)
  refine ⟨N,?_⟩
  intro r hr
  have hR : 0 < ((r+1:ℕ):ℝ) := by positivity
  have hr' : (N:ℝ) ≤ ((r+1:ℕ):ℝ) := by exact_mod_cast (show N ≤ r+1 by omega)
  have h := (div_lt_iff₀ he).mp (hN.trans_le hr')
  have h' : 1/((r+1:ℕ):ℝ) < eps := (div_lt_iff₀ hR).2 (by linarith)
  obtain ⟨hlo,hhi⟩ := roundedSlope_error k hk r
  rw [Real.dist_eq,abs_of_nonpos (by linarith : roundedSlope k r-k ≤ 0)]
  linarith

theorem fluid_continuousAt (beta t k : ℝ) (hk : 1 < k) : ContinuousAt (fluid beta t) k := by
  have hk0 : k ≠ 0 := by linarith
  have hk1 : k-1 ≠ 0 := by linarith
  unfold fluid entropy
  fun_prop (disch := assumption)

theorem off_resonant_fluid_eventual (beta t k eps : ℝ) (ht : 0 ≤ t) (hb : t < beta)
    (hk : 1 < k) (hsep : Real.log 3 ≠ k*Real.log 2) (he : 0 < eps) :
    ∃ N : ℕ, ∀ r ≥ N, fluid beta t k-eps ≤ fullPressure (r+1) beta t := by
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
  obtain ⟨N5,hN5⟩ := eventual_positive_fluid_lower a M delta beta t (eps/2) ha hM hdelta ht hb (by positivity)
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
  have h := hN5 r (roundedDefect k r) ((le_max_right _ _).trans hr) hd hak hkM hds
  change fluid beta t (roundedSlope k r)-eps/2 ≤ fullPressure (r+1) beta t at h
  have h3' : -(eps/2) < fluid beta t (roundedSlope k r) - fluid beta t k := h3.1
  linarith only [h,h3']

/-- Resonance is handled by continuity from neighbouring slopes, not by an
assumed uniform Diophantine gap estimate. -/
theorem interior_fluid_eventual (beta t k eps : ℝ) (ht : 0 ≤ t) (hb : t < beta)
    (hk : 1 < k) (he : 0 < eps) :
    ∃ N : ℕ, ∀ r ≥ N, fluid beta t k-eps ≤ fullPressure (r+1) beta t := by
  by_cases h : Real.log 3 = k*Real.log 2
  · obtain ⟨d,hd,hnear⟩ := Metric.continuousAt_iff.1 (fluid_continuousAt beta t k hk) (eps/2) (by positivity)
    let k' := k+d/2
    have hk' : 1 < k' := by dsimp [k']; linarith
    have hn : dist k' k < d := by rw [Real.dist_eq]; dsimp [k']; rw [abs_of_nonneg (by linarith : 0 ≤ k+d/2-k)]; linarith
    have hsep : Real.log 3 ≠ k'*Real.log 2 := by
      intro hh
      have hpos := mul_pos (show 0 < d/2 by positivity) (Real.log_pos (by norm_num : (1:ℝ) < 2))
      dsimp [k'] at hh
      nlinarith only [h,hh,hpos]
    have hf := hnear hn
    rw [Real.dist_eq,abs_lt] at hf
    obtain ⟨N,hN⟩ := off_resonant_fluid_eventual beta t k' (eps/2) ht hb hk' hsep (by positivity)
    refine ⟨N,?_⟩
    intro r hr
    linarith only [hN r hr,hf.1]
  · exact off_resonant_fluid_eventual beta t k eps ht hb hk h he

noncomputable def geometricSlope (b : ℝ) : ℝ := 1/(1-Real.exp (-b*Real.log 2))

theorem geometricSlope_gt_one (b : ℝ) (hb : 0 < b) : 1 < geometricSlope b := by
  unfold geometricSlope
  apply (lt_div_iff₀ (sub_pos.mpr (geom_q_lt_one b hb))).2
  linarith [Real.exp_pos (-b*Real.log 2)]

theorem geometric_entropy_identity (b : ℝ) (hb : 0 < b) :
    entropy (geometricSlope b)-b*geometricSlope b*Real.log 2=Real.log (geom b) := by
  let q := Real.exp (-b*Real.log 2)
  let k := geometricSlope b
  have hq : 0 < q := Real.exp_pos _
  have hq1 : 0 < 1-q := sub_pos.mpr (geom_q_lt_one b hb)
  have hk : k=1/(1-q) := rfl
  have hk1 : k-1=q/(1-q) := by rw [hk]; field_simp [hq1.ne'] <;> ring
  have hlog : Real.log q = -b*Real.log 2 := Real.log_exp _
  have hlk : Real.log k = -Real.log (1-q) := by rw [hk,Real.log_div (by norm_num : (1:ℝ) ≠ 0) hq1.ne',Real.log_one,zero_sub]
  have hlk1 : Real.log (k-1)=Real.log q-Real.log (1-q) := by rw [hk1,Real.log_div hq.ne' hq1.ne']
  change entropy k-b*k*Real.log 2=Real.log (q/(1-q))
  unfold entropy
  rw [hlk,hlk1,Real.log_div hq.ne' hq1.ne',hlog]
  ring

/-- Actual unrestricted nonnegative-source pressure on the infinite alphabet.
No logarithmic separation input is required. -/
theorem full_positive_pressure_limit (beta t : ℝ) (ht : 0 ≤ t) (hb : t < beta) :
    Filter.Tendsto (fun r : ℕ => fullPressure (r+1) beta t) Filter.atTop (nhds (positivePressure beta t)) := by
  apply Metric.tendsto_atTop.2
  intro eps he
  let k1 := geometricSlope beta
  let k2 := geometricSlope (beta-t)
  have hk1 := geometricSlope_gt_one beta (ht.trans_lt hb)
  have hk2 := geometricSlope_gt_one (beta-t) (sub_pos.mpr hb)
  have h1 := geometric_entropy_identity beta (ht.trans_lt hb)
  have h2 := geometric_entropy_identity (beta-t) (sub_pos.mpr hb)
  have ha : t*Real.log 3+Real.log (geom beta) ≤ fluid beta t k1 := by
    unfold fluid
    have h := mul_le_mul_of_nonneg_left (le_max_left (Real.log 3) (k1*Real.log 2)) ht
    change entropy k1-beta*k1*Real.log 2=Real.log (geom beta) at h1
    linarith only [h,h1]
  have hb' : Real.log (geom (beta-t)) ≤ fluid beta t k2 := by
    unfold fluid
    have h := mul_le_mul_of_nonneg_left (le_max_right (Real.log 3) (k2*Real.log 2)) ht
    change entropy k2-(beta-t)*k2*Real.log 2=Real.log (geom (beta-t)) at h2
    nlinarith only [h,h2]
  obtain ⟨N1,hN1⟩ := interior_fluid_eventual beta t k1 (eps/2) ht hb hk1 (by positivity)
  obtain ⟨N2,hN2⟩ := interior_fluid_eventual beta t k2 (eps/2) ht hb hk2 (by positivity)
  obtain ⟨N3,hN3⟩ := exists_nat_gt (Real.log 2/eps)
  refine ⟨max (max N1 N2) N3,?_⟩
  intro r hr
  have hlo1 := hN1 r ((le_max_left _ _).trans ((le_max_left _ _).trans hr))
  have hlo2 := hN2 r ((le_max_right _ _).trans ((le_max_left _ _).trans hr))
  have hu := full_positive_log_upper r beta t ht hb
  have hNnat : N3 ≤ r+1 := ((le_max_right _ _).trans hr).trans (Nat.le_succ r)
  have hN : (N3:ℝ) ≤ ((r+1:ℕ):ℝ) := by exact_mod_cast hNnat
  have he' := (div_lt_iff₀ he).mp (hN3.trans_le hN)
  have hsmall : Real.log 2/((r+1:ℕ):ℝ) < eps := (div_lt_iff₀ (by positivity : 0 < ((r+1:ℕ):ℝ))).2 (by linarith)
  have hlo : positivePressure beta t-eps/2 ≤ fullPressure (r+1) beta t := by
    unfold positivePressure
    rcases le_total (t*Real.log 3+Real.log (geom beta)) (Real.log (geom (beta-t))) with h | h
    · rw [max_eq_right h]; linarith only [hb',hlo2]
    · rw [max_eq_left h]; linarith only [ha,hlo1]
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [hlo,hu,hsmall,he]

end CollatzFormal.GeneralG66

#print axioms CollatzFormal.GeneralG66.roundedSlope_error
#print axioms CollatzFormal.GeneralG66.roundedSlope_tendsto
#print axioms CollatzFormal.GeneralG66.fluid_continuousAt
#print axioms CollatzFormal.GeneralG66.off_resonant_fluid_eventual
#print axioms CollatzFormal.GeneralG66.interior_fluid_eventual
#print axioms CollatzFormal.GeneralG66.geometricSlope_gt_one
#print axioms CollatzFormal.GeneralG66.geometric_entropy_identity
#print axioms CollatzFormal.GeneralG66.full_positive_pressure_limit
