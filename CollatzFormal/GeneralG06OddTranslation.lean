import CollatzFormal.GeneralG01AffineWords

namespace CollatzFormal.GeneralG06
open CollatzFormal.GeneralG01

theorem three_power_odd (n : ℕ) : 3^n % 2 = 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih] <;> norm_num

theorem two_power_even (a c : ℕ) : (2^(a+1)*c) % 2 = 0 := by
  have h : 2^(a+1)*c = 2*(2^a*c) := by rw [pow_succ]; ring
  rw [h]
  omega

theorem translation_odd (a : ℕ) (w : List ℕ) (ha : 0 < a) :
    translation (a :: w) % 2 = 1 := by
  cases a with
  | zero => omega
  | succ a =>
    rw [translation, Nat.add_mod, three_power_odd, two_power_even] <;> norm_num

theorem odd_power_factor_unique (a b c d : ℕ)
    (hc : c % 2 = 1) (hd : d % 2 = 1)
    (heq : 2^a*c = 2^b*d) : a = b ∧ c = d := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp at heq; exact ⟨rfl, heq⟩
    | succ b =>
      have h : c = 2^(b+1)*d := by simpa using heq
      have hm := congrArg (fun x : ℕ => x % 2) h
      rw [hc, two_power_even] at hm
      omega
  | succ a ih =>
    cases b with
    | zero =>
      have h : 2^(a+1)*c = d := by simpa using heq
      have hm := congrArg (fun x : ℕ => x % 2) h
      rw [two_power_even, hd] at hm
      omega
    | succ b =>
      have hleft : 2^(a+1)*c = 2*(2^a*c) := by rw [pow_succ]; ring
      have hright : 2^(b+1)*d = 2*(2^b*d) := by rw [pow_succ]; ring
      rw [hleft, hright] at heq
      have he := Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < (2 : ℕ)) heq
      obtain ⟨hab, hcd⟩ := ih b he
      exact ⟨congrArg Nat.succ hab, hcd⟩

end CollatzFormal.GeneralG06

#print axioms CollatzFormal.GeneralG06.three_power_odd
#print axioms CollatzFormal.GeneralG06.two_power_even
#print axioms CollatzFormal.GeneralG06.translation_odd
#print axioms CollatzFormal.GeneralG06.odd_power_factor_unique
