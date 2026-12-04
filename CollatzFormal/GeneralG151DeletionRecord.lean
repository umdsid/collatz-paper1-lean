import CollatzFormal.GeneralG120DenominatorFiber
import Mathlib
open scoped BigOperators
namespace CollatzFormal.GeneralG151

/-- Uniqueness of the deleted numerator in the actual short-residue interval. -/
theorem deleted_numerator_unique (d a C C' shift : ℕ)
    (ha : Nat.Coprime d a) (hC : C < d) (hC' : C' < d)
    (h1 : d ∣ a*C+shift) (h2 : d ∣ a*C'+shift) : C = C' := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · have he : C+(C'-C)=C' := by omega
    have hd := GeneralG120.bucket_difference d a C (C'-C) shift ha h1 (by rwa [he])
    have hp : 0 < C'-C := by omega
    have hle := Nat.le_of_dvd hp hd
    omega
  · have he : C'+(C-C')=C := by omega
    have hd := GeneralG120.bucket_difference d a C' (C-C') shift ha h2 (by rwa [he])
    have hp : 0 < C-C' := by omega
    have hle := Nat.le_of_dvd hp hd
    omega

/-- A record is injective if it determines the affine congruence and the bounded numerator
    together with an injective fixed-fiber reconstruction. -/
theorem record_injective {X R : Type*} (code : X → R) (num : X → ℕ)
    (d : ℕ) (a shift : R → ℕ)
    (hu : ∀ q, Nat.Coprime d (a q)) (hb : ∀ x, num x < d)
    (hc : ∀ x, d ∣ a (code x)*num x+shift (code x))
    (hr : ∀ x y, code x = code y → num x = num y → x = y) :
    Function.Injective code := by
  intro x y hxy
  apply hr x y hxy
  exact deleted_numerator_unique d (a (code x)) (num x) (num y) (shift (code x))
    (hu _) (hb x) (hb y) (hc x) (by rw [hxy]; exact hc y)

/-- Product reference mass bounds the cardinality of a set of low-cost retained records. -/
theorem weighted_card {ι : Type*} (X : Finset ι) (p : ι → ℝ) (B : ℝ)
    (h : ∀ x ∈ X, Real.exp (-B) ≤ p x) (hm : (∑ x ∈ X, p x) ≤ 1) :
    (X.card : ℝ) ≤ Real.exp B := by
  have hs : (X.card : ℝ)*Real.exp (-B) ≤ 1 := by
    calc
      _ = ∑ _x ∈ X, Real.exp (-B) := by simp [nsmul_eq_mul]
      _ ≤ ∑ x ∈ X, p x := Finset.sum_le_sum h
      _ ≤ 1 := hm
  have he := (mul_le_mul_of_nonneg_right hs (Real.exp_pos B).le)
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at he
  exact he
end CollatzFormal.GeneralG151
#print axioms CollatzFormal.GeneralG151.deleted_numerator_unique
#print axioms CollatzFormal.GeneralG151.record_injective
#print axioms CollatzFormal.GeneralG151.weighted_card
