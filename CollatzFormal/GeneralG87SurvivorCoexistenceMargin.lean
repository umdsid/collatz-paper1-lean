import CollatzFormal.GeneralG86SurvivorRestrictedMass

namespace CollatzFormal.GeneralG87
open CollatzFormal.GeneralG25 CollatzFormal.GeneralG43 CollatzFormal.GeneralG59
open CollatzFormal.GeneralG65 CollatzFormal.GeneralG74 CollatzFormal.GeneralG76
open CollatzFormal.GeneralG77 CollatzFormal.GeneralG81 CollatzFormal.GeneralG85

theorem survivor_entropy_deletion_eq (k : ℝ) (hk : 1 < k)
    (had : k*Real.log 2 ≤ Real.log 3) :
    entropy k = deletionCoeff k*Real.log 3 := by
  have he := survivor_cancellation_endpoint k hk had
  unfold growthScale at he
  rw [max_eq_left had] at he
  linarith only [he]

/-- A constructive uniform modulus of small entropy near the all-one slope. -/
theorem entropy_small_near_one (v : ℝ) (hv : 0 < v) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ k : ℝ, 1 < k → k < 1+delta → entropy k ≤ v := by
  let b := v/2
  let C := 2+|1+Real.log b|
  let delta := min 1 (b/C)
  have hb : 0 < b := by dsimp [b]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hd : 0 < delta := lt_min (by norm_num) (div_pos hb hC)
  refine ⟨delta,hd,?_⟩
  intro k hk hkd
  let x := k-1
  have hx : 0 < x := by dsimp [x]; linarith
  have hxd : x ≤ delta := by dsimp [x]; linarith
  have hx1 : x ≤ 1 := hxd.trans (min_le_left _ _)
  have hxb : x*C ≤ b := (le_div_iff₀ hC).mp (hxd.trans (min_le_right _ _))
  have hlog := Real.log_le_sub_one_of_pos (show 0 < k by linarith)
  have h1 := mul_le_mul_of_nonneg_left hlog (show 0 ≤ k by linarith)
  have h2 := mul_le_mul_of_nonneg_right (show k ≤ 2 by dsimp [x] at hx1; linarith) hx.le
  have hl := log_linear_budget (1/x) b (by positivity) hb
  rw [one_div,Real.log_inv] at hl
  have hl' := mul_le_mul_of_nonneg_left hl hx.le
  have heq : x*(b*x⁻¹) = b := by field_simp [hx.ne']
  have hab := mul_le_mul_of_nonneg_right (neg_le_abs (1+Real.log b)) hx.le
  have hsmall : -x*Real.log x ≤ b+x*|1+Real.log b| := by
    nlinarith only [hl',heq,hab]
  have hsum : k*Real.log k ≤ 2*x := by
    dsimp [x] at h2 ⊢
    linarith only [h1,h2]
  unfold entropy
  change k*Real.log k-x*Real.log x ≤ v
  dsimp [C] at hxb
  dsimp [b] at hxb hsmall
  nlinarith only [hsum,hsmall,hxb]

theorem freezingField_pos (beta : ℝ) (hb : 0 < beta) :
    0 < freezingField beta := by
  first
  | exact survivorFreeze_pos beta hb
  | exact survivorFreeze_pos beta
  | have hh : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hg : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
    let x := min ((Real.log 3/Real.log 2-1)/2) (Real.exp (-beta*Real.log 2)/2)
    have hx : 0 < x := lt_min (by have h := (lt_div_iff₀ hh).2 (by simpa using hg : 1*Real.log 2 < Real.log 3); linarith) (by positivity)
    have hxa := min_le_left ((Real.log 3/Real.log 2-1)/2) (Real.exp (-beta*Real.log 2)/2)
    change x ≤ _ at hxa
    have had : (1+x)*Real.log 2 ≤ Real.log 3 := by
      apply (le_div_iff₀ hh).mp
      have h := (lt_div_iff₀ hh).2 (by simpa using hg : 1*Real.log 2 < Real.log 3)
      linarith only [hxa,h]
    have hxb : x < Real.exp (-beta*Real.log 2) :=
      lt_of_le_of_lt (min_le_right _ _) (by have h := Real.exp_pos (-beta*Real.log 2); linarith)
    have hl := Real.log_lt_log hx hxb
    rw [Real.log_exp] at hl
    have hf := survivor_fluid_le_limit beta 0 (1+x) hb (by linarith) had
    rw [survivor_positive_formula beta 0 hb (le_refl _)] at hf
    unfold fluid at hf
    simp only [zero_mul,add_zero] at hf
    have he : entropy (1+x)-beta*(1+x)*Real.log 2 > -beta*Real.log 2 := by
      unfold entropy
      rw [show 1+x-1=x by ring]
      have h1 := mul_nonneg (show 0 ≤ 1+x by linarith)
        (Real.log_nonneg (show 1 ≤ 1+x by linarith))
      have h2 := mul_lt_mul_of_pos_left hl hx
      nlinarith only [h1,h2]
    unfold freezingField
    exact div_pos (by linarith only [he,hf]) (Real.log_pos (by norm_num))

/-- A uniform strict interior bucket margin at the actual freezing field. -/
theorem coexistence_margin (beta eps : ℝ) (hb : 0 < beta) (he : 0 < eps) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ k a : ℝ, 1 < k →
      k*Real.log 2 ≤ Real.log 3 → eps ≤ a → a ≤ Real.log 3-eps →
      bucketRate (Real.log 2) (Real.log 3) beta (freezingField beta)
        k (entropy k) (deletionCoeff k) a ≤ -beta*Real.log 2-eta := by
  have hh : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hg : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hu := freezingField_pos beta hb
  obtain ⟨delta,hd,hs⟩ := entropy_small_near_one (freezingField beta*eps/2) (by positivity)
  refine ⟨min (freezingField beta*eps/2) ((eps/Real.log 3)*(beta*Real.log 2*delta)),
    interior_margin_pos _ _ _ _ _ _ hh hg hb hu he hd,?_⟩
  intro k a hk had ha ha'
  have hf := survivor_fluid_le_limit beta (-freezingField beta) k hb hk had
  rw [frozen_branch beta (freezingField beta) hb (le_refl _)] at hf
  unfold fluid at hf
  rw [max_eq_left had] at hf
  have hf' : entropy k-beta*Real.log 2*k-freezingField beta*Real.log 3 ≤ -beta*Real.log 2 := by
    linarith only [hf]
  exact interior_bucket_uniform _ _ _ _ _ _ _ _ _ _ hh hg hb hu he hd hk.le
    (deletionCoeff_bounds k hk).1 ha ha' (survivor_entropy_deletion_eq k hk had).le hf' (hs k hk)

end CollatzFormal.GeneralG87

#print axioms CollatzFormal.GeneralG87.survivor_entropy_deletion_eq
#print axioms CollatzFormal.GeneralG87.entropy_small_near_one
#print axioms CollatzFormal.GeneralG87.freezingField_pos
#print axioms CollatzFormal.GeneralG87.coexistence_margin
