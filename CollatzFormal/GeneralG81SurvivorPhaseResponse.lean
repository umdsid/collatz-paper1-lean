import CollatzFormal.GeneralG80SurvivorGapBudget

namespace CollatzFormal.GeneralG81
open CollatzFormal.GeneralG25 CollatzFormal.GeneralG44 CollatzFormal.GeneralG47
open CollatzFormal.GeneralG54 CollatzFormal.GeneralG57 CollatzFormal.GeneralG63
open CollatzFormal.GeneralG65 CollatzFormal.GeneralG66 CollatzFormal.GeneralG67
open CollatzFormal.GeneralG74 CollatzFormal.GeneralG75 CollatzFormal.GeneralG76
open CollatzFormal.GeneralG76 CollatzFormal.GeneralG77 CollatzFormal.GeneralG78
open CollatzFormal.GeneralG79 CollatzFormal.GeneralG80

noncomputable def freezingField (beta : ℝ) : ℝ :=
  (survivorFluid beta 0+beta*Real.log 2)/Real.log 3

theorem survivor_max_formula (beta t : ℝ) (hb : 0 < beta) :
    survivorLimit beta t = max (-beta*Real.log 2) (survivorFluid beta 0+t*Real.log 3) := by
  by_cases ht : 0 ≤ t
  · have h := survivor_ground_le_limit beta t
    rw [survivor_positive_formula beta t hb ht] at h ⊢
    exact (max_eq_right h).symm
  · have h := survivor_attractive_formula beta (-t) hb
    rw [neg_neg] at h
    simpa only [sub_eq_add_neg, neg_mul, neg_neg] using h

theorem freezingField_nonnegative (beta : ℝ) (hb : 0 < beta) : 0 ≤ freezingField beta := by
  have h := survivor_ground_le_limit beta 0
  rw [survivor_positive_formula beta 0 hb (le_refl 0)] at h
  simp only [zero_mul,add_zero] at h
  unfold freezingField
  exact div_nonneg (by linarith) (Real.log_nonneg (by norm_num))

theorem fluid_branch (beta u : ℝ) (hb : 0 < beta) (hu : u ≤ freezingField beta) :
    survivorLimit beta (-u) = survivorFluid beta 0-u*Real.log 3 := by
  rw [survivor_max_formula beta (-u) hb]
  have he : survivorFluid beta 0 + (-u)*Real.log 3 = survivorFluid beta 0-u*Real.log 3 := by ring
  rw [he]
  have hg : 0 < Real.log 3 := Real.log_pos (by norm_num)
  unfold freezingField at hu
  have hh := (le_div_iff₀ hg).mp hu
  exact max_eq_right (by linarith)

theorem frozen_branch (beta u : ℝ) (hb : 0 < beta) (hu : freezingField beta ≤ u) :
    survivorLimit beta (-u) = -beta*Real.log 2 := by
  rw [survivor_max_formula beta (-u) hb]
  have he : survivorFluid beta 0 + (-u)*Real.log 3 = survivorFluid beta 0-u*Real.log 3 := by ring
  rw [he]
  have hg : 0 < Real.log 3 := Real.log_pos (by norm_num)
  unfold freezingField at hu
  have hh := (div_le_iff₀ hg).mp hu
  exact max_eq_left (by linarith)

theorem coexistence_equal (beta : ℝ) (hb : 0 < beta) :
    survivorFluid beta 0-freezingField beta*Real.log 3 = -beta*Real.log 2 := by
  rw [← fluid_branch beta (freezingField beta) hb (le_refl _)]
  exact frozen_branch beta (freezingField beta) hb (le_refl _)

/-- Exact finite differences of the limiting pressure inside the fluid region. -/
theorem fluid_field_increment (beta t q : ℝ) (hb : 0 < beta)
    (ht : -freezingField beta ≤ t) (hq : -freezingField beta ≤ t+q) :
    survivorLimit beta (t+q)-survivorLimit beta t = q*Real.log 3 := by
  have h1 := fluid_branch beta (-t) hb (by linarith)
  have h2 := fluid_branch beta (-(t+q)) hb (by linarith)
  rw [neg_neg] at h1 h2
  rw [h1,h2]
  ring

theorem frozen_field_increment (beta t q : ℝ) (hb : 0 < beta)
    (ht : t ≤ -freezingField beta) (hq : t+q ≤ -freezingField beta) :
    survivorLimit beta (t+q)-survivorLimit beta t = 0 := by
  have h1 := frozen_branch beta (-t) hb (by linarith)
  have h2 := frozen_branch beta (-(t+q)) hb (by linarith)
  rw [neg_neg] at h1 h2
  rw [h1,h2]
  ring

theorem coexistence_field_increment (beta q : ℝ) (hb : 0 < beta) :
    survivorLimit beta (-freezingField beta+q)-survivorLimit beta (-freezingField beta) =
      max 0 (q*Real.log 3) := by
  by_cases hq : 0 ≤ q
  · rw [fluid_field_increment beta (-freezingField beta) q hb (le_refl _) (by linarith)]
    exact (max_eq_right (mul_nonneg hq (Real.log_nonneg (by norm_num)))).symm
  · rw [frozen_field_increment beta (-freezingField beta) q hb (le_refl _) (by linarith)]
    exact (max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.log_nonneg (by norm_num)))).symm

end CollatzFormal.GeneralG81

#print axioms CollatzFormal.GeneralG81.survivor_max_formula
#print axioms CollatzFormal.GeneralG81.freezingField_nonnegative
#print axioms CollatzFormal.GeneralG81.fluid_branch
#print axioms CollatzFormal.GeneralG81.frozen_branch
#print axioms CollatzFormal.GeneralG81.coexistence_equal
#print axioms CollatzFormal.GeneralG81.fluid_field_increment
#print axioms CollatzFormal.GeneralG81.frozen_field_increment
#print axioms CollatzFormal.GeneralG81.coexistence_field_increment
