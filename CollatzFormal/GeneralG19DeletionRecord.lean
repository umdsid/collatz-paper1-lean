import CollatzFormal.GeneralG15SuffixGapRecovery

namespace CollatzFormal.GeneralG19
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG13 CollatzFormal.GeneralG15

/-- With a retained prefix (including the separating valuation), full
length and full total determine the missing suffix length and total.
The actual gap divisor then determines the deleted suffix. -/
theorem record_suffix_unique (p v w : List ℕ) (d : ℤ)
    (hv : ∀ a ∈ v, 0 < a) (hw : ∀ a ∈ w, 0 < a)
    (hl : (p++v).length = (p++w).length)
    (hk : valuationTotal (p++v) = valuationTotal (p++w))
    (hK : 0 < valuationTotal (p++v))
    (hd : 0 < d) (hg : d ∣ signedGap (p++v))
    (hbv : (translation v : ℤ) < d) (hbw : (translation w : ℤ) < d)
    (hcv : d ∣ (translation (p++v) : ℤ))
    (hcw : d ∣ (translation (p++w) : ℤ)) : p++v = p++w := by
  have hl' : v.length = w.length := by
    simp only [List.length_append] at hl
    omega
  have hk' : valuationTotal v = valuationTotal w := by
    simp only [valuationTotal_append] at hk
    omega
  have h := suffix_recovery_from_gap p v w d hv hw hl' hk' hK hd hg hbv hbw hcv hcw
  rw [h]

/-- Equal words split at a recorded cut have equal constituent lists. -/
theorem split_unique (u v x y : List ℕ)
    (hl : u.length = x.length) (h : u++v = x++y) : u = x ∧ v = y := by
  induction u generalizing x with
  | nil =>
    cases x with
    | nil => simp at h; exact ⟨rfl,h⟩
    | cons a x => simp at hl
  | cons a u ih =>
    cases x with
    | nil => simp at hl
    | cons b x =>
      have hl' : u.length = x.length := by simpa using hl
      have he : a = b ∧ u++v = x++y := by simpa using h
      obtain ⟨hu,hv⟩ := ih x hl' he.2
      exact ⟨by rw [he.1,hu],hv⟩

/-- The rotation seam, once its length is recorded, loses no word information. -/
theorem rotation_record_unique (u v x y : List ℕ)
    (hl : v.length = y.length) (h : v++u = y++x) : u++v = x++y := by
  obtain ⟨hv,hu⟩ := split_unique v u y x hl h
  rw [hu,hv]

end CollatzFormal.GeneralG19

#print axioms CollatzFormal.GeneralG19.record_suffix_unique
#print axioms CollatzFormal.GeneralG19.split_unique
#print axioms CollatzFormal.GeneralG19.rotation_record_unique
