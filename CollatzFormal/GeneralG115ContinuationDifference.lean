import CollatzFormal.GeneralG96ArithmeticBlockSemigroup

namespace CollatzFormal.GeneralG115
open CollatzFormal.GeneralG96

theorem continuation_num_den (u v w : Block)
    (ha : u.num = v.num) (hb : u.den = v.den) :
    (compose u w).num = (compose v w).num ∧
      (compose u w).den = (compose v w).den := by
  simp [compose, ha, hb]

theorem continuation_difference (u v w : Block) (hb : u.den = v.den) :
    (compose u w).add - (compose v w).add = w.num * (u.add - v.add) := by
  simp only [compose, hb]
  ring

theorem word_continuation_difference (u v w : List ℕ)
    (hb : u.sum = v.sum) :
    (wordBlock (u ++ w)).add - (wordBlock (v ++ w)).add =
      (3 : ℤ)^w.length * ((wordBlock u).add - (wordBlock v).add) := by
  simp only [word_append]
  rw [continuation_difference]
  · rw [word_num]
  · simp only [word_den, hb]

theorem continuation_preserves_distinction (u v w : Block)
    (hb : u.den = v.den) (hc : u.add ≠ v.add) (hw : w.num ≠ 0) :
    (compose u w).add ≠ (compose v w).add := by
  intro he
  have h := continuation_difference u v w hb
  rw [he, sub_self] at h
  exact hc (sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hw))

end CollatzFormal.GeneralG115

#print axioms CollatzFormal.GeneralG115.continuation_num_den
#print axioms CollatzFormal.GeneralG115.continuation_difference
#print axioms CollatzFormal.GeneralG115.word_continuation_difference
#print axioms CollatzFormal.GeneralG115.continuation_preserves_distinction
