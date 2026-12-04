import CollatzFormal.GeneralG44ActualGcdBuckets

namespace CollatzFormal.GeneralG50
open CollatzFormal.GeneralG21 CollatzFormal.GeneralG29 CollatzFormal.GeneralG25
open CollatzFormal.GeneralG43 CollatzFormal.GeneralG44

noncomputable def integralWords (r K : ℕ) : Finset (List ℕ) :=
  (fixedWords r K).filter (fun w => denominator w=1)

theorem integralWords_subset (r K : ℕ) : integralWords r K ⊆ divisorWords r K (fixedGap r K) := by
  intro w hw
  obtain ⟨hf,hQ⟩ := Finset.mem_filter.mp hw
  have he := denominator_exact w
  rw [hQ,one_mul,fixed_gap_eq r K w hf] at he
  apply gcdBucket_subset r K (fixedGap r K)
  exact Finset.mem_filter.mpr ⟨hf,he⟩

theorem actual_integral_word_count (r K : ℕ) (hr : 0<r) (hK : r<K) :
    ((integralWords r K).card:ℝ) ≤ prefactor r K*
      Real.exp ((r:ℝ)*entropy (slope r K)-deletionCoeff (slope r K)*Real.log (fixedGap r K:ℝ)) := by
  have h : ((integralWords r K).card:ℝ) ≤ ((divisorWords r K (fixedGap r K)).card:ℝ) := by
    exact_mod_cast Finset.card_le_card (integralWords_subset r K)
  exact h.trans (actual_per_divisor_polynomial r K (fixedGap r K) hr hK (fixed_gap_pos r K (by omega)))

end CollatzFormal.GeneralG50

#print axioms CollatzFormal.GeneralG50.integralWords_subset
#print axioms CollatzFormal.GeneralG50.actual_integral_word_count
