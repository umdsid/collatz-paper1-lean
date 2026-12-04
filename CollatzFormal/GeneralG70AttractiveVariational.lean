import CollatzFormal.GeneralG69AttractiveSector
import CollatzFormal.GeneralG30SectorPressure

namespace CollatzFormal.GeneralG70
open CollatzFormal.GeneralG25 CollatzFormal.GeneralG43 CollatzFormal.GeneralG64
open CollatzFormal.GeneralG65 CollatzFormal.GeneralG66 CollatzFormal.GeneralG69

noncomputable def attractiveRates (beta u : ℝ) : Set ℝ :=
  {x | x = -beta*Real.log 2 ∨ ∃ k : ℝ, 1 < k ∧ x = fluid beta (-u) k}

noncomputable def attractivePressure (beta u : ℝ) : ℝ := sSup (attractiveRates beta u)

theorem geometricSlope_log_ratio (b : ℝ) (hb : 0 < b) :
    Real.log (geometricSlope b)-Real.log (geometricSlope b-1)=b*Real.log 2 := by
  let q := Real.exp (-b*Real.log 2)
  have hq : 0 < q := Real.exp_pos _
  have h1 : 0 < 1-q := sub_pos.mpr (geom_q_lt_one b hb)
  have he : geometricSlope b-1=q/(1-q) := by
    change 1/(1-q)-1=q/(1-q)
    field_simp [h1.ne'] <;> ring
  rw [he,Real.log_div hq.ne' h1.ne']
  change Real.log (1/(1-q))-(Real.log q-Real.log (1-q))=b*Real.log 2
  rw [Real.log_div (by norm_num : (1:ℝ) ≠ 0) h1.ne',Real.log_one]
  dsimp [q]
  rw [Real.log_exp]
  ring

theorem geometricSlope_sub_one (b : ℝ) (hb : 0 < b) : geometricSlope b-1=geom b := by
  let q := Real.exp (-b*Real.log 2)
  have h : 0 < 1-q := sub_pos.mpr (geom_q_lt_one b hb)
  change 1/(1-q)-1=q/(1-q)
  field_simp [h.ne'] <;> ring

theorem entropy_geometric_upper (b k : ℝ) (hb : 0 < b) (hk : 1 < k) :
    entropy k-b*k*Real.log 2 ≤ Real.log (geom b) := by
  have h := entropy_tangent (geometricSlope b) k (geometricSlope_gt_one b hb) hk
  rw [geometricSlope_log_ratio b hb] at h
  have he := geometric_entropy_identity b hb
  nlinarith only [h,he]

theorem attractiveRates_bounded (beta u : ℝ) (hb : 0 < beta) (hu : 0 ≤ u) :
    BddAbove (attractiveRates beta u) := by
  refine ⟨max (-beta*Real.log 2) (Real.log (geom beta)),?_⟩
  intro x hx
  change x = -beta*Real.log 2 ∨ ∃ k : ℝ, 1 < k ∧ x=fluid beta (-u) k at hx
  rcases hx with rfl | ⟨k,hk,rfl⟩
  · exact le_max_left _ _
  · apply le_trans _ (le_max_right _ _)
    have h := entropy_geometric_upper beta k hb hk
    have hm : 0 ≤ max (Real.log 3) (k*Real.log 2) := (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)).trans (le_max_left _ _)
    unfold fluid
    nlinarith only [h,mul_nonneg hu hm]

theorem attractive_ground_le (beta u : ℝ) (hb : 0 < beta) (hu : 0 ≤ u) :
    -beta*Real.log 2 ≤ attractivePressure beta u := by
  exact le_csSup (attractiveRates_bounded beta u hb hu) (Or.inl rfl)

theorem attractive_fluid_le (beta u k : ℝ) (hb : 0 < beta) (hu : 0 ≤ u) (hk : 1 < k) :
    fluid beta (-u) k ≤ attractivePressure beta u := by
  exact le_csSup (attractiveRates_bounded beta u hb hu) (Or.inr ⟨k,hk,rfl⟩)

/-- Elementary numerical comparison for the high-slope branch, proved using
rational log tangents and exp(1/4)^4 = exp 1. -/
theorem beta_split_constant : (Real.exp 1)⁻¹ ≤ (2:ℝ)/3*Real.log 2 := by
  have h1 := Real.log_le_sub_one_of_pos (by norm_num : 0 < (4:ℝ)/5)
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : 0 < (5:ℝ)/6)
  have h3 := Real.log_le_sub_one_of_pos (by norm_num : 0 < (6:ℝ)/7)
  have h4 := Real.log_le_sub_one_of_pos (by norm_num : 0 < (7:ℝ)/8)
  rw [Real.log_div (by norm_num : (4:ℝ) ≠ 0) (by norm_num : (5:ℝ) ≠ 0)] at h1
  rw [Real.log_div (by norm_num : (5:ℝ) ≠ 0) (by norm_num : (6:ℝ) ≠ 0)] at h2
  rw [Real.log_div (by norm_num : (6:ℝ) ≠ 0) (by norm_num : (7:ℝ) ≠ 0)] at h3
  rw [Real.log_div (by norm_num : (7:ℝ) ≠ 0) (by norm_num : (8:ℝ) ≠ 0)] at h4
  have ha : Real.log (4:ℝ)=2*Real.log 2 := by
    rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.log_pow] <;> norm_num
  have hb : Real.log (8:ℝ)=3*Real.log 2 := by
    rw [show (8:ℝ)=(2:ℝ)^3 by norm_num,Real.log_pow] <;> norm_num
  have hl : (5:ℝ)/8 ≤ Real.log 2 := by linarith only [h1,h2,h3,h4,ha,hb]
  have he : Real.exp (1:ℝ)=(Real.exp (1/4))^4 := by
    rw [← CollatzFormal.GeneralG60.exp_nat_weight]; norm_num
  have hp : (5:ℝ)/4 ≤ Real.exp (1/4) := by linarith only [Real.add_one_le_exp ((1:ℝ)/4)]
  have hpow := pow_le_pow_left₀ (by norm_num : 0 ≤ (5:ℝ)/4) hp 4
  rw [← he] at hpow
  have hh : (12:ℝ)/5 ≤ Real.exp 1 := by norm_num at hpow; linarith only [hpow]
  rw [← one_div]
  apply (div_le_iff₀ (Real.exp_pos 1)).2
  have hprod := mul_le_mul (show (5:ℝ)/12 ≤ (2:ℝ)/3*Real.log 2 by linarith only [hl]) hh (by norm_num : 0 ≤ (12:ℝ)/5) (by positivity : 0 ≤ (2:ℝ)/3*Real.log 2)
  norm_num at hprod
  exact hprod

theorem resonance_small_geom (k : ℝ) (hk : 1 < k) (hm : k*Real.log 2 < Real.log 3) :
    Real.log (k-1) ≤ -(2:ℝ)/3*Real.log 2 := by
  have hh : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow := Real.log_le_log (by norm_num : 0 < (3:ℝ)^5) (by norm_num : (3:ℝ)^5 ≤ (2:ℝ)^8)
  rw [Real.log_pow,Real.log_pow] at hpow
  norm_num at hpow
  have hk' : k ≤ (8:ℝ)/5 := by
    by_contra hn
    have hh' := mul_lt_mul_of_pos_right (lt_of_not_ge hn) hh
    linarith only [hh',hm,hpow]
  have hl := Real.log_le_log (show 0 < k-1 by linarith) (show k-1 ≤ (3:ℝ)/5 by linarith only [hk'])
  have hlog := Real.log_le_log (by norm_num : 0 < ((3:ℝ)/5)^3*(2:ℝ)^2) (by norm_num : ((3:ℝ)/5)^3*(2:ℝ)^2 ≤ 1)
  rw [Real.log_mul (by norm_num : ((3:ℝ)/5)^3 ≠ 0) (by norm_num : (2:ℝ)^2 ≠ 0),Real.log_pow,Real.log_pow,Real.log_one] at hlog
  norm_num at hlog
  linarith only [hl,hlog]

theorem small_beta_weighted_rate (beta u : ℝ) (hb : 0 < beta) (hu : 0 ≤ u) (hsmall : beta < 2/3) :
    max (-beta*Real.log 2) (Real.log (geom (beta+u))) ≤ attractivePressure beta u := by
  apply max_le (attractive_ground_le beta u hb hu)
  let k := geometricSlope (beta+u)
  have hk : 1 < k := geometricSlope_gt_one _ (by linarith)
  by_cases hm : Real.log 3 ≤ k*Real.log 2
  · have h := geometric_entropy_identity (beta+u) (by linarith)
    change entropy k-(beta+u)*k*Real.log 2=Real.log (geom (beta+u)) at h
    have he : fluid beta (-u) k=Real.log (geom (beta+u)) := by
      unfold fluid
      rw [max_eq_right hm]
      nlinarith only [h]
    rw [← he]
    exact attractive_fluid_le beta u k hb hu hk
  · have hl := resonance_small_geom k hk (lt_of_not_ge hm)
    change Real.log (geometricSlope (beta+u)-1) ≤ _ at hl
    rw [geometricSlope_sub_one (beta+u) (by linarith)] at hl
    have h := mul_le_mul_of_nonneg_right hsmall.le (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    exact (show Real.log (geom (beta+u)) ≤ -beta*Real.log 2 by linarith only [h,hl]).trans (attractive_ground_le beta u hb hu)

theorem ordinary_cancellation_rate (beta u k : ℝ) (hb : 0 < beta) (hu : 0 ≤ u) (hk : 1 < k)
    (hcase : k ≤ 2 ∨ (2:ℝ)/3 ≤ beta) :
    entropy k-deletionCoeff k*growthScale k-beta*k*Real.log 2 ≤ attractivePressure beta u := by
  have hh : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsp : 0 ≤ Real.log k-Real.log (k-1) := sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))
  have hdiv : ((Real.log k-Real.log (k-1))/Real.log 2)*Real.log 2=Real.log k-Real.log (k-1) := by field_simp [hh.ne']
  have h1 := mul_le_mul_of_nonneg_left (le_max_right (Real.log 3) (k*Real.log 2)) (div_nonneg hsp hh.le)
  have h1' : entropy k-((Real.log k-Real.log (k-1))/Real.log 2)*growthScale k ≤ Real.log (k-1) := by
    change ((Real.log k-Real.log (k-1))/Real.log 2)*(k*Real.log 2) ≤ ((Real.log k-Real.log (k-1))/Real.log 2)*growthScale k at h1
    unfold entropy
    have h2 := congrArg (fun x : ℝ => x*k) hdiv
    nlinarith only [h1,h2]
  rw [canonical_cancellation_endpoint k hk]
  apply le_trans _ (attractive_ground_le beta u hb hu)
  have hbase : -beta*k*Real.log 2 ≤ -beta*Real.log 2 := by
    nlinarith only [mul_nonneg (show 0 ≤ k-1 by linarith) (mul_nonneg hb.le hh.le)]
  rcases hcase with h2 | hbeta
  · have hz := Real.log_nonpos (show 0 ≤ k-1 by linarith) (show k-1 ≤ 1 by linarith)
    rw [max_eq_left (h1'.trans hz)]
    linarith only [hbase]
  · have hrate := CollatzFormal.GeneralG30.large_slope_bound k beta (Real.log 2)
    by_cases h2 : k ≤ 2
    · have hz := Real.log_nonpos (show 0 ≤ k-1 by linarith) (show k-1 ≤ 1 by linarith)
      rw [max_eq_left (h1'.trans hz)]
      linarith only [hbase]
    · have hbeta' := beta_split_constant.trans (mul_le_mul_of_nonneg_right hbeta hh.le)
      have hlarge := hrate (le_of_lt (lt_of_not_ge h2)) hbeta'
      rcases le_total 0 (entropy k-((Real.log k-Real.log (k-1))/Real.log 2)*growthScale k) with hpos | hneg
      · rw [max_eq_right hpos]
        linarith only [hlarge,h1']
      · rw [max_eq_left hneg]
        linarith only [hbase]

end CollatzFormal.GeneralG70

#print axioms CollatzFormal.GeneralG70.geometricSlope_log_ratio
#print axioms CollatzFormal.GeneralG70.geometricSlope_sub_one
#print axioms CollatzFormal.GeneralG70.entropy_geometric_upper
#print axioms CollatzFormal.GeneralG70.attractiveRates_bounded
#print axioms CollatzFormal.GeneralG70.attractive_ground_le
#print axioms CollatzFormal.GeneralG70.attractive_fluid_le
#print axioms CollatzFormal.GeneralG70.beta_split_constant
#print axioms CollatzFormal.GeneralG70.resonance_small_geom
#print axioms CollatzFormal.GeneralG70.small_beta_weighted_rate
#print axioms CollatzFormal.GeneralG70.ordinary_cancellation_rate
