import Mathlib

open scoped BigOperators
namespace CollatzFormal.GeneralG51

/-- The divisor cardinality is the product of the choices of prime exponents. -/
theorem divisor_card_product (N : ℕ) (hN : N ≠ 0) :
    N.divisors.card = ∏ p ∈ N.factorization.support, (N.factorization p+1) := by
  classical
  rw [Nat.divisors_eq_map_attach_Iic_factorization_prod_pow hN, Finset.card_map,
    Finset.card_attach, Finsupp.card_Iic]
  simp

theorem prime_power_product (N : ℕ) (hN : N ≠ 0) :
    ∏ p ∈ N.factorization.support, p^(N.factorization p) = N := by
  exact Nat.prod_factorization_pow_eq_self hN

theorem exponent_choices_le_pow (e : ℕ) : e+1 ≤ 2^e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    rw [pow_succ]
    omega

/-- An integer-only prime power estimate with a fixed loss for small primes. -/
theorem small_prime_power_bound (J p e : ℕ) (hJ : 0<J) (hp : 2≤p) :
    (e+1)^J ≤ J^J*p^e := by
  let q := e/J
  have hrem := Nat.mod_lt e hJ
  have hdiv := Nat.mod_add_div e J
  have hq : J*q ≤ e := by
    dsimp [q]
    omega
  have hsize : e+1 ≤ J*(q+1) := by
    rw [Nat.mul_succ]
    dsimp [q] at *
    omega
  have hpow : q+1 ≤ p^q := (exponent_choices_le_pow q).trans (Nat.pow_le_pow_left hp q)
  have hbase := hsize.trans (Nat.mul_le_mul_left J hpow)
  calc
    _ ≤ (J*p^q)^J := Nat.pow_le_pow_left hbase J
    _ = J^J*p^(J*q) := by rw [mul_pow, ← pow_mul, Nat.mul_comm q J]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0<p) hq)

theorem large_prime_power_bound (J p e : ℕ) (hp : 2^J≤p) :
    (e+1)^J ≤ p^e := by
  calc
    _ ≤ (2^e)^J := Nat.pow_le_pow_left (exponent_choices_le_pow e) J
    _ = (2^J)^e := by simp only [← pow_mul, Nat.mul_comm e J]
    _ ≤ _ := Nat.pow_le_pow_left hp e

end CollatzFormal.GeneralG51

#print axioms CollatzFormal.GeneralG51.divisor_card_product
#print axioms CollatzFormal.GeneralG51.prime_power_product
#print axioms CollatzFormal.GeneralG51.exponent_choices_le_pow
#print axioms CollatzFormal.GeneralG51.small_prime_power_bound
#print axioms CollatzFormal.GeneralG51.large_prime_power_bound
