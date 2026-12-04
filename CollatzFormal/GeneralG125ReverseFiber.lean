import CollatzFormal.GeneralG120DenominatorFiber

namespace CollatzFormal.GeneralG125

/-- Reverse continuation uses the prefix multiplier as the unit. -/
theorem reverse_difference (d B C delta shift : ℕ)
    (hB : Nat.Coprime d B) (h1 : d ∣ B*C+shift)
    (h2 : d ∣ B*(C+delta)+shift) : d ∣ delta :=
  GeneralG120.bucket_difference d B C delta shift hB h1 h2

theorem reverse_spacing (G d D B C delta shift Q : ℕ)
    (hB : Nat.Coprime d B) (h1 : d ∣ B*C+shift)
    (h2 : d ∣ B*(C+delta)+shift) (hf : d*D = G)
    (hdelta : 0 < delta) (hQ : D ≤ Q) : G ≤ Q*delta :=
  GeneralG120.affine_bucket_spacing G d D B C delta shift Q hB h1 h2 hf hdelta hQ

/-- Middle-block coefficient, with both exterior blocks fixed. -/
theorem middle_difference (A B C a b c delta p q e : ℕ) :
    p*(a*C+B*(c+delta))+B*b*e =
      (p*(a*C+B*c)+B*b*e)+p*B*delta := by ring

end CollatzFormal.GeneralG125

#print axioms CollatzFormal.GeneralG125.reverse_difference
#print axioms CollatzFormal.GeneralG125.reverse_spacing
#print axioms CollatzFormal.GeneralG125.middle_difference
