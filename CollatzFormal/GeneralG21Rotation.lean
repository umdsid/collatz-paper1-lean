import CollatzFormal.GeneralG14CyclicGcd

open scoped BigOperators
namespace CollatzFormal.GeneralG21
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG13 CollatzFormal.GeneralG14

def cancellation (w : List ℕ) : ℕ := Nat.gcd (translation w) (signedGap w).natAbs

theorem positive_total_ge_length (w : List ℕ) (hw : ∀ a ∈ w, 0 < a) :
    w.length ≤ valuationTotal w := by
  induction w with
  | nil => simp [valuationTotal]
  | cons a w ih =>
    have ha := hw a (by simp)
    have h := ih (fun b hb => hw b (List.mem_cons_of_mem _ hb))
    simp only [List.length_cons, valuationTotal]
    omega

theorem rotate_append_cancellation (u v : List ℕ)
    (hw : ∀ a ∈ u ++ v, 0 < a) : cancellation (u++v) = cancellation (v++u) := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih =>
    have ha : 0 < a := hw a (by simp)
    have hrot : ∀ b ∈ u ++ (v++[a]), 0 < b := by
      intro b hb
      apply hw b
      simp only [List.mem_append, List.mem_cons, List.mem_singleton] at hb ⊢
      tauto
    have h := ih (v++[a]) hrot
    have hh := cyclic_gcd_invariant a (u++v) ha
    change cancellation (a::(u++v)) = cancellation ((u++v)++[a]) at hh
    calc
      cancellation ((a::u)++v) = cancellation (a::(u++v)) := rfl
      _ = cancellation ((u++v)++[a]) := hh
      _ = cancellation (u++(v++[a])) := by rw [List.append_assoc]
      _ = cancellation ((v++[a])++u) := h
      _ = cancellation (v++(a::u)) := by simp [List.append_assoc]

theorem valuation_le_total (w : List ℕ) (a : ℕ) (ha : a ∈ w) : a ≤ valuationTotal w := by
  induction w with
  | nil => simp at ha
  | cons b w ih =>
    simp only [valuationTotal]
    rcases List.mem_cons.mp ha with h | h
    · omega
    · have hh := ih h
      omega

end CollatzFormal.GeneralG21

#print axioms CollatzFormal.GeneralG21.positive_total_ge_length
#print axioms CollatzFormal.GeneralG21.rotate_append_cancellation
#print axioms CollatzFormal.GeneralG21.valuation_le_total
