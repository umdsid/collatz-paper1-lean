import CollatzFormal.GeneralG06OddTranslation

namespace CollatzFormal.GeneralG09
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG06

theorem all_one_total (r : ℕ) : valuationTotal (List.replicate r 1) = r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change 1 + valuationTotal (List.replicate r 1) = r+1
    rw [ih]
    omega

theorem all_one_translation (r : ℕ) :
    3^r = 2^r + translation (List.replicate r 1) := by
  induction r with
  | zero => norm_num [translation]
  | succ r ih =>
    have he : translation (List.replicate (r+1) 1) = 3^r + 2*translation (List.replicate r 1) := by
      simp [List.replicate_succ, translation]
    rw [he, pow_succ, pow_succ, ih]
    ring

theorem all_one_gap (r : ℕ) : 3^r - 2^r = translation (List.replicate r 1) := by
  have h := all_one_translation r
  omega

theorem all_one_reduced_denominator (r : ℕ) :
    (3^(r+1)-2^(r+1)) /
      Nat.gcd (translation (List.replicate (r+1) 1)) (3^(r+1)-2^(r+1)) = 1 := by
  rw [all_one_gap, Nat.gcd_self]
  have ho : translation (List.replicate (r+1) 1) % 2 = 1 := by
    simpa [List.replicate_succ] using translation_odd 1 (List.replicate r 1) (by norm_num)
  have hp : 0 < translation (List.replicate (r+1) 1) := by omega
  exact Nat.div_self hp

end CollatzFormal.GeneralG09

#print axioms CollatzFormal.GeneralG09.all_one_total
#print axioms CollatzFormal.GeneralG09.all_one_translation
#print axioms CollatzFormal.GeneralG09.all_one_gap
#print axioms CollatzFormal.GeneralG09.all_one_reduced_denominator
