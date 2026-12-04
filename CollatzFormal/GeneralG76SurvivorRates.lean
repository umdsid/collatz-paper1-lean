import CollatzFormal.GeneralG75SurvivorRotation

namespace CollatzFormal.GeneralG76
open CollatzFormal.GeneralG25 CollatzFormal.GeneralG64 CollatzFormal.GeneralG65
open CollatzFormal.GeneralG66 CollatzFormal.GeneralG70 CollatzFormal.GeneralG74

noncomputable def resonanceSlope : ℝ := Real.log 3/Real.log 2
noncomputable def survivorSlope (beta : ℝ) : ℝ := min (geometricSlope beta) resonanceSlope
noncomputable def survivorFluid (beta t : ℝ) : ℝ := fluid beta t (survivorSlope beta)
noncomputable def survivorLimit (beta t : ℝ) : ℝ := max (-beta*Real.log 2) (survivorFluid beta t)

theorem resonanceSlope_gt_one : 1 < resonanceSlope := by
  unfold resonanceSlope
  apply (lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).2
  simpa using Real.log_lt_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) < 3)

theorem resonanceSlope_scale : resonanceSlope*Real.log 2=Real.log 3 := by
  unfold resonanceSlope
  field_simp [(Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']

theorem survivorSlope_admissible (beta : ℝ) (hb : 0 < beta) :
    1 < survivorSlope beta ∧ survivorSlope beta*Real.log 2 ≤ Real.log 3 := by
  refine ⟨lt_min (geometricSlope_gt_one beta hb) resonanceSlope_gt_one,?_⟩
  have h := mul_le_mul_of_nonneg_right (min_le_right (geometricSlope beta) resonanceSlope) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  rwa [resonanceSlope_scale] at h

theorem log_ratio_antitone (x y : ℝ) (hx : 1 < x) (hxy : x ≤ y) :
    Real.log y-Real.log (y-1) ≤ Real.log x-Real.log (x-1) := by
  have hxp : 0 < x := by linarith
  have hyp : 0 < y := by linarith
  have hx1 : 0 < x-1 := by linarith
  have hy1 : 0 < y-1 := by linarith
  have hrat : y/(y-1) ≤ x/(x-1) := by
    apply (div_le_div_iff₀ hy1 hx1).2
    nlinarith only [hxy]
  have h := Real.log_le_log (div_pos hyp hy1) hrat
  rwa [Real.log_div hyp.ne' hy1.ne',Real.log_div hxp.ne' hx1.ne'] at h

theorem survivorFluid_maximizes (beta t k : ℝ) (hb : 0 < beta) (hk : 1 < k)
    (had : k*Real.log 2 ≤ Real.log 3) : fluid beta t k ≤ survivorFluid beta t := by
  let x := survivorSlope beta
  have hx := (survivorSlope_admissible beta hb).1
  have hxg := (survivorSlope_admissible beta hb).2
  have h := entropy_tangent x k hx hk
  change fluid beta t k ≤ fluid beta t x
  unfold fluid
  rw [max_eq_left had,max_eq_left hxg]
  by_cases hg : geometricSlope beta ≤ resonanceSlope
  · have he : x=geometricSlope beta := min_eq_left hg
    rw [he,geometricSlope_log_ratio beta hb] at h
    rw [he]
    nlinarith only [h]
  · have hr : resonanceSlope ≤ geometricSlope beta := le_of_lt (lt_of_not_ge hg)
    have he : x=resonanceSlope := min_eq_right hr
    have hkr : k ≤ resonanceSlope := (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).2 had
    have hder := log_ratio_antitone resonanceSlope (geometricSlope beta) resonanceSlope_gt_one hr
    rw [geometricSlope_log_ratio beta hb] at hder
    rw [he] at h ⊢
    have hprod := mul_le_mul_of_nonpos_left hder (sub_nonpos.mpr hkr)
    nlinarith only [h,hprod]

theorem survivor_ground_le_limit (beta t : ℝ) : -beta*Real.log 2 ≤ survivorLimit beta t := by
  exact le_max_left _ _

theorem survivor_fluid_le_limit (beta t k : ℝ) (hb : 0 < beta) (hk : 1 < k)
    (had : k*Real.log 2 ≤ Real.log 3) : fluid beta t k ≤ survivorLimit beta t := by
  exact (survivorFluid_maximizes beta t k hb hk had).trans (le_max_right _ _)

theorem survivorFluid_explicit (beta t : ℝ) (hb : 0 < beta) :
    survivorFluid beta t=entropy (survivorSlope beta)-beta*survivorSlope beta*Real.log 2+t*Real.log 3 := by
  unfold survivorFluid fluid
  rw [max_eq_left (survivorSlope_admissible beta hb).2]

theorem survivorFluid_above_ground (beta : ℝ) (hb : 0 < beta) :
    -beta*Real.log 2 < survivorFluid beta 0 := by
  let x := survivorSlope beta
  have hx := (survivorSlope_admissible beta hb).1
  have hder := log_ratio_antitone x (geometricSlope beta) hx (min_le_left _ _)
  rw [geometricSlope_log_ratio beta hb] at hder
  have hprod := mul_le_mul_of_nonneg_left hder (show 0 ≤ x-1 by linarith)
  have hlog := Real.log_pos hx
  rw [survivorFluid_explicit beta 0 hb]
  change -beta*Real.log 2 < entropy x-beta*x*Real.log 2+0*Real.log 3
  unfold entropy
  nlinarith only [hprod,hlog]

theorem survivor_positive_formula (beta t : ℝ) (hb : 0 < beta) (ht : 0 ≤ t) :
    survivorLimit beta t=survivorFluid beta 0+t*Real.log 3 := by
  have he : survivorFluid beta t=survivorFluid beta 0+t*Real.log 3 := by
    rw [survivorFluid_explicit beta t hb,survivorFluid_explicit beta 0 hb]
    ring
  unfold survivorLimit
  rw [he,max_eq_right (by nlinarith only [survivorFluid_above_ground beta hb,mul_nonneg ht (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3))])]

theorem survivor_attractive_formula (beta u : ℝ) (hb : 0 < beta) :
    survivorLimit beta (-u)=max (-beta*Real.log 2) (survivorFluid beta 0-u*Real.log 3) := by
  unfold survivorLimit
  rw [survivorFluid_explicit beta (-u) hb,survivorFluid_explicit beta 0 hb]
  congr 1
  ring

noncomputable def survivorFreeze (beta : ℝ) : ℝ := (survivorFluid beta 0+beta*Real.log 2)/Real.log 3

theorem survivorFreeze_pos (beta : ℝ) (hb : 0 < beta) : 0 < survivorFreeze beta := by
  unfold survivorFreeze
  exact div_pos (by linarith only [survivorFluid_above_ground beta hb]) (Real.log_pos (by norm_num))

theorem survivor_freeze_below (beta u : ℝ) (hb : 0 < beta) (hu : u ≤ survivorFreeze beta) :
    survivorLimit beta (-u)=survivorFluid beta 0-u*Real.log 3 := by
  rw [survivor_attractive_formula beta u hb]
  unfold survivorFreeze at hu
  have h := (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 3))).mp hu
  exact max_eq_right (by linarith only [h])

theorem survivor_freeze_above (beta u : ℝ) (hb : 0 < beta) (hu : survivorFreeze beta ≤ u) :
    survivorLimit beta (-u) = -beta*Real.log 2 := by
  rw [survivor_attractive_formula beta u hb]
  unfold survivorFreeze at hu
  have h := (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 3))).mp hu
  exact max_eq_left (by linarith only [h])

end CollatzFormal.GeneralG76

#print axioms CollatzFormal.GeneralG76.resonanceSlope_gt_one
#print axioms CollatzFormal.GeneralG76.resonanceSlope_scale
#print axioms CollatzFormal.GeneralG76.survivorSlope_admissible
#print axioms CollatzFormal.GeneralG76.log_ratio_antitone
#print axioms CollatzFormal.GeneralG76.survivorFluid_maximizes
#print axioms CollatzFormal.GeneralG76.survivor_ground_le_limit
#print axioms CollatzFormal.GeneralG76.survivor_fluid_le_limit
#print axioms CollatzFormal.GeneralG76.survivorFluid_explicit
#print axioms CollatzFormal.GeneralG76.survivorFluid_above_ground
#print axioms CollatzFormal.GeneralG76.survivor_positive_formula
#print axioms CollatzFormal.GeneralG76.survivor_attractive_formula
#print axioms CollatzFormal.GeneralG76.survivorFreeze_pos
#print axioms CollatzFormal.GeneralG76.survivor_freeze_below
#print axioms CollatzFormal.GeneralG76.survivor_freeze_above
