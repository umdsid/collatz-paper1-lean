import CollatzFormal.GeneralG29ActualDenominator
import CollatzFormal.GeneralG15SuffixGapRecovery
import CollatzFormal.GeneralG02ScaledAction

open scoped BigOperators
namespace CollatzFormal.GeneralG36
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG10 CollatzFormal.GeneralG14 CollatzFormal.GeneralG15 CollatzFormal.GeneralG21 CollatzFormal.GeneralG29 CollatzFormal.GeneralG02

theorem displacement_gcd_bound (w : List ℕ) (n x : ℤ)
    (hg : Guarded w n x) (hK : 0 < valuationTotal w) (hne : x ≠ n) :
    cancellation w ≤ (x-n).natAbs := by
  let d := cancellation w
  have hd1 : d ∣ translation w := Nat.gcd_dvd_left _ _
  have hd2 : d ∣ (CollatzFormal.GeneralG13.signedGap w).natAbs := Nat.gcd_dvd_right _ _
  have hdiv := (displacement_common_divisor w n x (d:ℤ) hg hK ((nat_dvd_abs_gap d _).mpr hd2)).mp (by exact_mod_cast hd1)
  have hpos : 0 < (x-n).natAbs := by
    by_contra hn
    have hz : (x-n).natAbs = 0 := by omega
    have he : x-n = 0 := by simpa using hz
    omega
  exact Nat.le_of_dvd hpos ((nat_dvd_abs_gap d _).mp hdiv)

theorem displacement_pressure_separation (A D G Q n x r : ℝ)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hn : 0 ≤ n) (hr : 0 ≤ r)
    (hQ : 0 ≤ Q) (hgap : Q*G=|A-D|) (hG : G ≤ x+n)
    (hx : x*D ≤ n*(r+1)*A) : D*|A-D| ≤ Q*n*(r+2)*max A D := by
  have h1 := mul_le_mul_of_nonneg_right hG hD
  have hr1 : 0 ≤ r + 1 := by linarith only [hr]
  have h2 : n * (r + 1) * A ≤ n * (r + 1) * max A D :=
    mul_le_mul_of_nonneg_left (le_max_left A D) (mul_nonneg hn hr1)
  have h3 : n * D ≤ n * max A D :=
    mul_le_mul_of_nonneg_left (le_max_right A D) hn
  have h4 : G*D ≤ n*(r+2)*max A D := by
    calc
      G * D ≤ (x + n) * D := h1
      _ = x * D + n * D := by ring
      _ ≤ n * (r + 1) * A + n * D := add_le_add hx (le_refl (n * D))
      _ ≤ n * (r + 1) * max A D + n * max A D := add_le_add h2 h3
      _ = n * (r + 2) * max A D := by ring
  exact denominator_separation_algebra A D G Q n r hD hQ hgap h4

end CollatzFormal.GeneralG36

#print axioms CollatzFormal.GeneralG36.displacement_gcd_bound
#print axioms CollatzFormal.GeneralG36.displacement_pressure_separation
