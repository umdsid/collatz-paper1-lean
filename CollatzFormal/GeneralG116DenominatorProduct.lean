import CollatzFormal.GeneralG115ContinuationDifference

namespace CollatzFormal.GeneralG116

/-- Cancellation of the common multiplier is an explicit coprimality input. -/
theorem common_divisor_difference (G a C delta shift : ℕ)
    (ha : Nat.Coprime (Nat.gcd (Nat.gcd G (a*C+shift))
      (Nat.gcd G (a*(C+delta)+shift))) a) :
    Nat.gcd (Nat.gcd G (a*C+shift)) (Nat.gcd G (a*(C+delta)+shift)) ∣ delta := by
  let d := Nat.gcd (Nat.gcd G (a*C+shift)) (Nat.gcd G (a*(C+delta)+shift))
  have h1 : d ∣ a*C+shift :=
    dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have h2 : d ∣ a*(C+delta)+shift :=
    dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have hd : d ∣ a*delta := by
    have he : a*(C+delta)+shift = (a*C+shift)+a*delta := by ring
    rw [he] at h2
    have hs := Nat.dvd_sub h2 h1
    simpa using hs
  exact ha.dvd_of_dvd_mul_left hd

/-- Product inequality with exact reduced-factorization witnesses. -/
theorem denominator_product (G d1 d2 D1 D2 delta : ℕ)
    (hG : 0 < G) (h1 : d1*D1 = G) (h2 : d2*D2 = G)
    (hd : Nat.gcd d1 d2 ∣ delta) (hdelta : 0 < delta) :
    G ≤ D1*D2*delta := by
  have hd1 : d1 ∣ G := ⟨D1,h1.symm⟩
  have hd2 : d2 ∣ G := ⟨D2,h2.symm⟩
  have hl : Nat.lcm d1 d2 ≤ G :=
    Nat.le_of_dvd hG (Nat.lcm_dvd hd1 hd2)
  have hg : Nat.gcd d1 d2 ≤ delta := Nat.le_of_dvd hdelta hd
  have hp : d1*d2 ≤ delta*G := by
    calc
      _ = Nat.gcd d1 d2 * Nat.lcm d1 d2 := (Nat.gcd_mul_lcm d1 d2).symm
      _ ≤ _ := Nat.mul_le_mul hg hl
  have h := Nat.mul_le_mul_right (D1*D2) hp
  have he : (d1*d2)*(D1*D2) = G*G := by
    calc
      _ = (d1*D1)*(d2*D2) := by ring
      _ = _ := by rw [h1,h2]
  rw [he] at h
  have hh : G*G ≤ G*(D1*D2*delta) := by
    calc
      _ ≤ (delta*G)*(D1*D2) := h
      _ = _ := by ring
  by_contra hn
  have hlt : D1*D2*delta < G := by omega
  have hc := mul_lt_mul_of_pos_left hlt hG
  exact (not_lt_of_ge hh) hc

/-- Actual gcd denominators; the common divisor is coprime to the continuation multiplier. -/
theorem actual_denominator_product (G a C delta shift : ℕ)
    (hG : 0 < G) (hdelta : 0 < delta)
    (ha : Nat.Coprime (Nat.gcd (Nat.gcd G (a*C+shift))
      (Nat.gcd G (a*(C+delta)+shift))) a) :
    G ≤ (G / Nat.gcd G (a*C+shift)) *
      (G / Nat.gcd G (a*(C+delta)+shift)) * delta := by
  apply denominator_product G (Nat.gcd G (a*C+shift))
    (Nat.gcd G (a*(C+delta)+shift)) _ _ delta hG
  · rw [mul_comm]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  · rw [mul_comm]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  · exact common_divisor_difference G a C delta shift ha
  · exact hdelta

/-- Both reduced denominators cannot be strictly below the packing threshold. -/
theorem two_small_impossible (G D1 D2 W Q : ℕ)
    (hp : G ≤ D1*D2*W) (h1 : D1 ≤ Q) (h2 : D2 ≤ Q)
    (hgap : Q*Q*W < G) : False := by
  have h := Nat.mul_le_mul_right W (Nat.mul_le_mul h1 h2)
  omega

end CollatzFormal.GeneralG116

#print axioms CollatzFormal.GeneralG116.common_divisor_difference
#print axioms CollatzFormal.GeneralG116.denominator_product
#print axioms CollatzFormal.GeneralG116.actual_denominator_product
#print axioms CollatzFormal.GeneralG116.two_small_impossible
