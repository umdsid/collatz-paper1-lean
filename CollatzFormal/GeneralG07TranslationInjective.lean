import CollatzFormal.GeneralG06OddTranslation

namespace CollatzFormal.GeneralG07
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG06

/-- Full positive alphabet, fixed length and total. The last letter is
recovered from the total; preceding letters are recovered by parity. -/
theorem translation_injective_fixed_total (w v : List ℕ)
    (hw : ∀ a ∈ w, 0 < a) (hv : ∀ a ∈ v, 0 < a)
    (hlen : w.length = v.length)
    (htot : valuationTotal w = valuationTotal v)
    (hC : translation w = translation v) : w = v := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v => simp at hlen
  | cons a w ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      have hl : w.length = v.length := by simpa using hlen
      have ha : 0 < a := hw a (by simp)
      have hb : 0 < b := hv b (by simp)
      have hw' : ∀ j ∈ w, 0 < j := by
        intro j hj
        exact hw j (List.mem_cons_of_mem _ hj)
      have hv' : ∀ j ∈ v, 0 < j := by
        intro j hj
        exact hv j (List.mem_cons_of_mem _ hj)
      cases w with
      | nil =>
        cases v with
        | nil =>
          have hab : a = b := by simpa [valuationTotal] using htot
          subst b
          rfl
        | cons e v => simp at hl
      | cons c w =>
        cases v with
        | nil => simp at hl
        | cons e v =>
          have hc := translation_odd c w (hw' c (by simp))
          have he := translation_odd e v (hv' e (by simp))
          have ht : 2^a*translation (c :: w) = 2^b*translation (e :: v) := by
            change 3^(c :: w).length + 2^a*translation (c :: w) =
              3^(e :: v).length + 2^b*translation (e :: v) at hC
            rw [hl] at hC
            exact Nat.add_left_cancel hC
          obtain ⟨hab, htail⟩ := odd_power_factor_unique a b _ _ hc he ht
          subst b
          have htot' : valuationTotal (c :: w) = valuationTotal (e :: v) := by
            change a + valuationTotal (c :: w) = a + valuationTotal (e :: v) at htot
            exact Nat.add_left_cancel htot
          have htailword := ih (e :: v) hw' hv' hl htot' htail
          rw [htailword]

end CollatzFormal.GeneralG07

#print axioms CollatzFormal.GeneralG07.translation_injective_fixed_total
