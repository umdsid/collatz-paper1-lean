import CollatzFormal.GeneralG116DenominatorProduct

namespace CollatzFormal.GeneralG120

/-- Two numerator values in the same divisibility bucket have spacing divisible by d. -/
theorem bucket_difference (d a C delta shift : ℕ)
    (ha : Nat.Coprime d a) (h1 : d ∣ a*C+shift)
    (h2 : d ∣ a*(C+delta)+shift) : d ∣ delta := by
  have he : a*(C+delta)+shift = (a*C+shift)+a*delta := by ring
  rw [he] at h2
  have hs := Nat.dvd_sub h2 h1
  have hd : d ∣ a*delta := by simpa using hs
  exact ha.dvd_of_dvd_mul_left hd

/-- Equal positive denominators and a common gap force equal divisor factors. -/
theorem equal_factor (d1 d2 D G : ℕ) (hD : 0 < D)
    (h1 : d1*D = G) (h2 : d2*D = G) : d1 = d2 := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · have hh := mul_lt_mul_of_pos_right h hD
    rw [h1,h2] at hh
    exact (lt_irrefl G) hh
  · have hh := mul_lt_mul_of_pos_right h hD
    rw [h2,h1] at hh
    exact (lt_irrefl G) hh

/-- Same-denominator spacing is linear in the denominator cutoff, not quadratic. -/
theorem bucket_spacing (G d D delta Q : ℕ)
    (hfactor : d*D = G) (hd : d ∣ delta)
    (hdelta : 0 < delta) (hQ : D ≤ Q) : G ≤ Q*delta := by
  have hle : d ≤ delta := Nat.le_of_dvd hdelta hd
  calc
    G = d*D := hfactor.symm
    _ ≤ delta*Q := Nat.mul_le_mul hle hQ
    _ = Q*delta := Nat.mul_comm _ _

/-- Direct bucket bound from affine continuation and exact reduced factorization. -/
theorem affine_bucket_spacing (G d D a C delta shift Q : ℕ)
    (ha : Nat.Coprime d a) (h1 : d ∣ a*C+shift)
    (h2 : d ∣ a*(C+delta)+shift) (hf : d*D = G)
    (hdelta : 0 < delta) (hQ : D ≤ Q) : G ≤ Q*delta :=
  bucket_spacing G d D delta Q hf (bucket_difference d a C delta shift ha h1 h2) hdelta hQ

end CollatzFormal.GeneralG120

#print axioms CollatzFormal.GeneralG120.bucket_difference
#print axioms CollatzFormal.GeneralG120.equal_factor
#print axioms CollatzFormal.GeneralG120.bucket_spacing
#print axioms CollatzFormal.GeneralG120.affine_bucket_spacing
