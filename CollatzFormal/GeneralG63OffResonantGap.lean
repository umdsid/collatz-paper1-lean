import CollatzFormal.GeneralG62InfinitePartition

namespace CollatzFormal.GeneralG63
open CollatzFormal.GeneralG44 CollatzFormal.GeneralG60

theorem fixedGap_real_abs (r K : ℕ) :
    (fixedGap r K:ℝ) = |(3:ℝ)^r-(2:ℝ)^K| := by
  unfold fixedGap
  push_cast <;> simp

theorem fixedGap_exp_abs (r K : ℕ) :
    (fixedGap r K:ℝ) = |Real.exp ((r:ℝ)*Real.log 3)-Real.exp ((K:ℝ)*Real.log 2)| := by
  rw [fixedGap_real_abs]
  rw [mul_comm (r:ℝ),mul_comm (K:ℝ),exp_nat_weight,exp_nat_weight,Real.exp_log (by norm_num : (0:ℝ) < 3),Real.exp_log (by norm_num : (0:ℝ) < 2)]

theorem exp_gap_upper (a b : ℝ) : |Real.exp a-Real.exp b| ≤ Real.exp (max a b) := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab,abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hab))]
    linarith [Real.exp_nonneg a]
  · rw [max_eq_left hba,abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba))]
    linarith [Real.exp_nonneg b]

theorem fixedGap_log_max_upper (r K : ℕ) (hK : 0 < K) :
    Real.log (fixedGap r K:ℝ) ≤ max ((r:ℝ)*Real.log 3) ((K:ℝ)*Real.log 2) := by
  have h := exp_gap_upper ((r:ℝ)*Real.log 3) ((K:ℝ)*Real.log 2)
  rw [← fixedGap_exp_abs] at h
  have hl := Real.log_le_log (by exact_mod_cast fixed_gap_pos r K hK : 0 < (fixedGap r K:ℝ)) h
  simpa using hl

theorem exp_gap_lower_half (a b : ℝ) (h : Real.log 2 ≤ |a-b|) :
    Real.exp (max a b)/2 ≤ |Real.exp a-Real.exp b| := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab,abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hab))]
    rw [abs_of_nonpos (sub_nonpos.mpr hab)] at h
    have h' : a+Real.log 2 ≤ b := by linarith
    have he := Real.exp_le_exp.mpr h'
    rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 2)] at he
    linarith
  · rw [max_eq_left hba,abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba))]
    rw [abs_of_nonneg (sub_nonneg.mpr hba)] at h
    have h' : b+Real.log 2 ≤ a := by linarith
    have he := Real.exp_le_exp.mpr h'
    rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 2)] at he
    linarith

theorem fixedGap_log_off_resonance (r K : ℕ) (h : Real.log 2 ≤ |(r:ℝ)*Real.log 3-(K:ℝ)*Real.log 2|) :
    max ((r:ℝ)*Real.log 3) ((K:ℝ)*Real.log 2)-Real.log 2 ≤ Real.log (fixedGap r K:ℝ) := by
  have hh := exp_gap_lower_half _ _ h
  rw [← fixedGap_exp_abs] at hh
  have hl := Real.log_le_log (show 0 < Real.exp (max ((r:ℝ)*Real.log 3) ((K:ℝ)*Real.log 2))/2 by positivity) hh
  rw [Real.log_div (Real.exp_pos _).ne' (by norm_num : (2:ℝ) ≠ 0),Real.log_exp] at hl
  exact hl

end CollatzFormal.GeneralG63

#print axioms CollatzFormal.GeneralG63.fixedGap_real_abs
#print axioms CollatzFormal.GeneralG63.fixedGap_exp_abs
#print axioms CollatzFormal.GeneralG63.exp_gap_upper
#print axioms CollatzFormal.GeneralG63.fixedGap_log_max_upper
#print axioms CollatzFormal.GeneralG63.exp_gap_lower_half
#print axioms CollatzFormal.GeneralG63.fixedGap_log_off_resonance
