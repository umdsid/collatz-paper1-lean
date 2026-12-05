import CollatzFormal.GeneralG97ExactIntegerTrace
import CollatzFormal.GeneralG155ElementarySector

namespace CollatzFormal.GeneralG158
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG96 CollatzFormal.GeneralG97 CollatzFormal.GeneralG155

theorem word_add_translation (w : List ℕ) : (wordBlock w).add = (translation w:ℤ) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp [wordBlock,compose,stepBlock,word_num,ih,translation] <;> ring

theorem word_den_total (w : List ℕ) : (wordBlock w).den = (2:ℤ)^valuationTotal w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [wordBlock,compose,stepBlock,ih,valuationTotal,pow_add,mul_comm] <;> ring

/-- First failing prefix: non-descent forces the starting value below the
    explicit numerator envelope divided by the positive arithmetic gap. -/
theorem first_failure_bound (w : List ℕ) (x y : ℤ) (b : ℕ)
    (hx : 0 ≤ x) (hxy : x ≤ y) (ht : Trace w x y)
    (hb : b ≤ valuationTotal w)
    (hp : ∀ j < w.length, (2:ℕ)^(valuationTotal (w.take j)) ≤ 3^j) :
    ((2:ℤ)^b-3^w.length)*x ≤ (w.length*3^(w.length-1):ℕ) := by
  have he := contracting_nondesc_bound (wordBlock w) x y (by rw [word_den_total]; positivity) (trace_affine w x y ht) hxy
  rw [word_den_total,word_num,word_add_translation] at he
  have hnum : (translation w:ℤ) ≤ (w.length*3^(w.length-1):ℕ) := by exact_mod_cast numerator_bound w hp
  have hpow : (2:ℤ)^b ≤ 2^valuationTotal w := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < (2:ℕ)) hb
  have hh := mul_le_mul_of_nonneg_right (sub_le_sub_right hpow ((3:ℤ)^w.length)) hx
  exact hh.trans (he.trans hnum)

/-- The exponential gap bound converts a first-failure numerator cutoff into a polynomial budget. -/
theorem cutoff_budget (j lambda c scale : ℝ) (hj : 0 ≤ j) (hc : 0 < c) (hs : 0 < scale)
    (hl : c/scale ≤ lambda) : j/(3*(Real.exp lambda-1)) ≤ j*scale/(3*c) := by
  have hp : 0 < lambda := (div_pos hc hs).trans_le hl
  have he : lambda ≤ Real.exp lambda-1 := by linarith [Real.add_one_le_exp lambda]
  have hden : 0 < 3*(Real.exp lambda-1) := by linarith
  apply (div_le_div_iff₀ hden (by positivity : 0 < 3*c)).2
  have hh := (div_le_iff₀ hs).mp (hl.trans he)
  have h := mul_le_mul_of_nonneg_left hh (show 0 ≤ 3*j by positivity)
  nlinarith only [h]
end CollatzFormal.GeneralG158

#print axioms CollatzFormal.GeneralG158.word_add_translation
#print axioms CollatzFormal.GeneralG158.word_den_total
#print axioms CollatzFormal.GeneralG158.first_failure_bound
#print axioms CollatzFormal.GeneralG158.cutoff_budget
