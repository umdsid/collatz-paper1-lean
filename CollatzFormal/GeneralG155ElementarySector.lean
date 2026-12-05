import CollatzFormal.GeneralG75SurvivorRotation
import CollatzFormal.GeneralG17SuffixEnvelope
import CollatzFormal.GeneralG07TranslationInjective
import CollatzFormal.GeneralG39SelectedDeletion

namespace CollatzFormal.GeneralG155
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG07 CollatzFormal.GeneralG17
open CollatzFormal.GeneralG19 CollatzFormal.GeneralG21 CollatzFormal.GeneralG22
open CollatzFormal.GeneralG44 CollatzFormal.GeneralG74

/-- The numerator envelope uses all proper multiplicative prefixes. -/
theorem numerator_bound (w : List ℕ)
    (hp : ∀ j < w.length, (2:ℕ)^(valuationTotal (w.take j)) ≤ 3^j) :
    translation w ≤ w.length * 3^(w.length-1) := by
  have h := translation_envelope w 1 (3^(w.length-1)) (by
    intro j hj
    have he : w.length-1-j+j=w.length-1 := by omega
    calc
      1 * 3^(w.length-1-j) * 2^(valuationTotal (w.take j)) ≤
          3^(w.length-1-j)*3^j := by
            simp only [one_mul]
            exact Nat.mul_le_mul_left _ (hp j hj)
      _ = _ := by rw [← pow_add,he])
  simpa using h

/-- Convert the actual survivor constraint into an integer numerator bound. -/
theorem survivor_numerator_bound (r K : ℕ) (w : List ℕ) (hw : w ∈ survivorWords r K) :
    translation w ≤ r*3^(r-1) := by
  obtain ⟨hl,_,_,hs⟩ := (survivorWords_mem r K w).mp hw
  have hb := numerator_bound w (by
    intro j hj
    have hh := hs j hj.le
    rw [prefixTotal_take] at hh
    by_contra hn
    have hp : (3:ℝ)^j < (2:ℝ)^(valuationTotal (w.take j)) := by
      exact_mod_cast lt_of_not_ge hn
    have hlog := Real.log_lt_log (by positivity) hp
    rw [Real.log_pow, Real.log_pow] at hlog
    linarith only [hh,hlog])
  simpa only [hl] using hb

/-- Count positive survivor numerators divisible by d. The zero numerator
    is excluded, so the record space has exactly floor(B/d) elements. -/
theorem survivor_bucket_count (r K d : ℕ) (hr : 0 < r) (hd : 0 < d) :
    ((survivorWords r K).filter (fun w => d ∣ translation w)).card ≤ (r*3^(r-1))/d := by
  classical
  let V := (survivorWords r K).filter (fun w => d ∣ translation w)
  let B := r*3^(r-1)
  have hquot : ∀ w ∈ V, translation w / d * d = translation w := by
    intro w hw
    exact Nat.div_mul_cancel (Finset.mem_filter.mp hw).2
  have hpos : ∀ w ∈ V, 0 < translation w / d := by
    intro w hw
    have hl := ((survivorWords_mem r K w).mp (Finset.mem_filter.mp hw).1).1
    have hne : w ≠ [] := by
      intro he
      rw [he] at hl
      simp at hl
      omega
    have ht := CollatzFormal.GeneralG39.translation_pos_of_nonempty w hne
    apply Nat.pos_of_ne_zero
    intro hz
    have hh := hquot w hw
    rw [hz,zero_mul] at hh
    exact (Nat.ne_of_gt ht) hh.symm
  have hc : V.card ≤ (Finset.range (B/d)).card := by
    apply Finset.card_le_card_of_injOn (fun w => translation w/d-1)
    · intro w hw
      apply Finset.mem_range.mpr
      have h : translation w / d ≤ B/d := Nat.div_le_div_right (survivor_numerator_bound r K w (Finset.mem_filter.mp hw).1)
      have hp := hpos w hw
      change translation w/d-1 < B/d
      omega
    · intro u hu v hv he
      obtain ⟨hul,hut,hup,_⟩ := (survivorWords_mem r K u).mp (Finset.mem_filter.mp hu).1
      obtain ⟨hvl,hvt,hvp,_⟩ := (survivorWords_mem r K v).mp (Finset.mem_filter.mp hv).1
      have hqu := hpos u hu
      have hqv := hpos v hv
      change translation u/d-1 = translation v/d-1 at he
      have hq : translation u/d=translation v/d := by omega
      apply translation_injective_fixed_total u v hup hvp (hul.trans hvl.symm) (hut.trans hvt.symm)
      calc
        translation u = translation u / d * d := (hquot u hu).symm
        _ = translation v / d * d := by rw [hq]
        _ = translation v := hquot v hv
  simpa [V,B] using hc

/-- At coexistence the elementary entropy envelope has strict excess. -/
theorem elementary_excess (s g t F P : ℝ) (hs : s < g) (ht : t < 0)
    (hP : P=F+t*g) : P < F+t*s := by
  have h := mul_lt_mul_of_neg_left hs ht
  linarith
end CollatzFormal.GeneralG155

#print axioms CollatzFormal.GeneralG155.numerator_bound
#print axioms CollatzFormal.GeneralG155.survivor_numerator_bound
#print axioms CollatzFormal.GeneralG155.survivor_bucket_count
#print axioms CollatzFormal.GeneralG155.elementary_excess
