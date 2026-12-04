import Mathlib

namespace CollatzFormal.GeneralG01

/-- Arithmetic word definitions on the full natural valuation alphabet.
Positive valuations are imposed by the application, not by a two-symbol encoding. -/
def valuationTotal : List ℕ → ℕ
  | [] => 0
  | a :: w => a + valuationTotal w

def translation : List ℕ → ℕ
  | [] => 0
  | a :: w => 3^w.length + 2^a * translation w

theorem valuationTotal_append (w v : List ℕ) :
    valuationTotal (w ++ v) = valuationTotal w + valuationTotal v := by
  induction w with
  | nil => simp [valuationTotal]
  | cons a w ih => simp [valuationTotal, ih, Nat.add_assoc]

theorem translation_append (w v : List ℕ) :
    translation (w ++ v) = 3^v.length * translation w + 2^(valuationTotal w) * translation v := by
  induction w with
  | nil => simp [translation, valuationTotal]
  | cons a w ih =>
    simp only [List.cons_append, translation, valuationTotal, List.length_append, ih, pow_add]
    ring

theorem cyclic_translation_balance (a : ℕ) (v : List ℕ) :
    2^a * translation (v ++ [a]) + 3^(v.length+1) =
      3 * translation (a :: v) + 2^(valuationTotal (a :: v)) := by
  rw [translation_append]
  simp [translation, valuationTotal, pow_succ, pow_add] <;> ring

end CollatzFormal.GeneralG01

#print axioms CollatzFormal.GeneralG01.valuationTotal_append
#print axioms CollatzFormal.GeneralG01.translation_append
#print axioms CollatzFormal.GeneralG01.cyclic_translation_balance
