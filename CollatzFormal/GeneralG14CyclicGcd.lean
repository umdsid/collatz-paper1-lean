import CollatzFormal.GeneralG13GapUnits

namespace CollatzFormal.GeneralG14
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG13

theorem cyclic_gap (a : ℕ) (w : List ℕ) : signedGap (a::w) = signedGap (w++[a]) := by
  simp [signedGap,valuationTotal_append,valuationTotal,Nat.add_comm]

/-- All common divisors of the gap and translation are invariant under rotation. -/
theorem cyclic_common_divisor (a : ℕ) (w : List ℕ) (ha : 0 < a) (d : ℤ)
    (hd : d ∣ signedGap (a::w)) :
    (d ∣ (translation (a::w) : ℤ)) ↔ (d ∣ (translation (w++[a]) : ℤ)) := by
  have hK : 0 < valuationTotal (a::w) := by simp [valuationTotal]; omega
  have hr : 0 < (a::w).length := by simp
  obtain ⟨i,j,h2⟩ := gap_two_unit _ _ d hK hd
  obtain ⟨v,z,hpow⟩ := unit_power d 2 i j a h2
  obtain ⟨i3,j3,h3⟩ := gap_three_unit _ _ d hr hd
  obtain ⟨c,hc⟩ := hd
  have hb : (2:ℤ)^a*(translation (w++[a]) : ℤ) = 3*(translation (a::w) : ℤ)-signedGap (a::w) := by
    have h : (2:ℤ)^a*(translation (w++[a]) : ℤ)+(3:ℤ)^(w.length+1) =
        3*(translation (a::w) : ℤ)+(2:ℤ)^(valuationTotal (a::w)) := by
      exact_mod_cast cyclic_translation_balance a w
    simp only [signedGap,List.length_cons]
    nlinarith only [h]
  constructor
  · rintro ⟨l,hl⟩
    apply (cancel_unit_divisibility d ((2:ℤ)^a) v z _ hpow).mp
    exact ⟨3*l-c,by rw [hb,hl,hc]; ring⟩
  · rintro ⟨l,hl⟩
    apply (cancel_unit_divisibility d 3 i3 j3 _ h3).mp
    refine ⟨(2:ℤ)^a*l+c,?_⟩
    rw [hl,hc] at hb
    nlinarith only [hb]

theorem nat_dvd_abs_gap (d : ℕ) (x : ℤ) :
    ((d:ℤ) ∣ x) ↔ d ∣ x.natAbs := by
  cases x with
  | ofNat n =>
    change ((d:ℤ) ∣ (n:ℤ)) ↔ d ∣ n
    constructor
    · intro h
      exact_mod_cast h
    · intro h
      exact_mod_cast h
  | negSucc n =>
    change ((d:ℤ) ∣ -((n+1:ℕ):ℤ)) ↔ d ∣ n+1
    constructor
    · rintro ⟨k,hk⟩
      have hpos : ((d:ℤ) ∣ ((n+1:ℕ):ℤ)) := by
        refine ⟨-k,?_⟩
        rw [mul_neg, ← hk, neg_neg]
      exact_mod_cast hpos
    · intro h
      have hpos : ((d:ℤ) ∣ ((n+1:ℕ):ℤ)) := by
        exact_mod_cast h
      obtain ⟨k,hk⟩ := hpos
      refine ⟨-k,?_⟩
      rw [mul_neg, ← hk]

theorem cyclic_gcd_invariant (a : ℕ) (w : List ℕ) (ha : 0 < a) :
    Nat.gcd (translation (a::w)) (signedGap (a::w)).natAbs =
    Nat.gcd (translation (w++[a])) (signedGap (w++[a])).natAbs := by
  rw [← cyclic_gap a w]
  apply Nat.dvd_antisymm
  · let d := Nat.gcd (translation (a::w)) (signedGap (a::w)).natAbs
    have hg : d ∣ (signedGap (a::w)).natAbs := Nat.gcd_dvd_right _ _
    have ht : d ∣ translation (a::w) := Nat.gcd_dvd_left _ _
    have hz := (cyclic_common_divisor a w ha (d:ℤ) ((nat_dvd_abs_gap d _).mpr hg)).mp (by exact_mod_cast ht)
    exact Nat.dvd_gcd (by exact_mod_cast hz) hg
  · let d := Nat.gcd (translation (w++[a])) (signedGap (a::w)).natAbs
    have hg : d ∣ (signedGap (a::w)).natAbs := Nat.gcd_dvd_right _ _
    have ht : d ∣ translation (w++[a]) := Nat.gcd_dvd_left _ _
    have hz := (cyclic_common_divisor a w ha (d:ℤ) ((nat_dvd_abs_gap d _).mpr hg)).mpr (by exact_mod_cast ht)
    exact Nat.dvd_gcd (by exact_mod_cast hz) hg

end CollatzFormal.GeneralG14

#print axioms CollatzFormal.GeneralG14.cyclic_gap
#print axioms CollatzFormal.GeneralG14.cyclic_common_divisor
#print axioms CollatzFormal.GeneralG14.nat_dvd_abs_gap
#print axioms CollatzFormal.GeneralG14.cyclic_gcd_invariant
