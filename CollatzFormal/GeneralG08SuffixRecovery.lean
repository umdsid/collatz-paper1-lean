import CollatzFormal.GeneralG07TranslationInjective

namespace CollatzFormal.GeneralG08
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG07

theorem bounded_multiple_unique (d x y z : ℤ)
    (hd : 0 < d) (hx0 : 0 ≤ x) (hxd : x < d)
    (hy0 : 0 ≤ y) (hyd : y < d) (heq : x-y = d*z) : x = y := by
  by_cases hz : z = 0
  · rw [hz, mul_zero] at heq
    omega
  · exfalso
    by_cases hp : 0 < z
    · have h1 : 1 ≤ z := by omega
      have h2 := mul_le_mul_of_nonneg_left h1 hd.le
      nlinarith only [h2, heq, hxd, hy0]
    · have h1 : z ≤ -1 := by omega
      have h2 := mul_le_mul_of_nonneg_left h1 hd.le
      nlinarith only [h2, heq, hx0, hyd]

/-- Exact cancellation using a supplied integral Bezout witness. -/
theorem bounded_affine_residue_unique (d t inv k c x y z : ℤ)
    (hd : 0 < d) (hx0 : 0 ≤ x) (hxd : x < d)
    (hy0 : 0 ≤ y) (hyd : y < d)
    (hu : inv*t = 1+d*k) (heq : c+t*x = c+t*y+d*z) : x = y := by
  have ht : t*(x-y) = d*z := by nlinarith only [heq]
  have hh : x-y = d*(inv*z-k*(x-y)) := by
    calc
      x-y = (inv*t)*(x-y)-d*k*(x-y) := by rw [hu]; ring
      _ = inv*(t*(x-y))-d*k*(x-y) := by ring
      _ = d*(inv*z-k*(x-y)) := by rw [ht]; ring
  exact bounded_multiple_unique d x y _ hd hx0 hxd hy0 hyd hh

/-- The arithmetic uniqueness step of the adaptive encoding. Existence of
 the Bezout witness and the cardinality of the record space are separate. -/
theorem deleted_suffix_unique (v w : List ℕ) (d t inv k c z : ℤ)
    (hv : ∀ a ∈ v, 0 < a) (hw : ∀ a ∈ w, 0 < a)
    (hl : v.length = w.length) (hk : valuationTotal v = valuationTotal w)
    (hd : 0 < d) (hbv : (translation v : ℤ) < d)
    (hbw : (translation w : ℤ) < d)
    (hu : inv*t = 1+d*k)
    (heq : c+t*(translation v : ℤ) = c+t*(translation w : ℤ)+d*z) : v = w := by
  have hnv : 0 ≤ (translation v : ℤ) := by positivity
  have hnw : 0 ≤ (translation w : ℤ) := by positivity
  have hxy := bounded_affine_residue_unique d t inv k c
    (translation v : ℤ) (translation w : ℤ) z hd hnv hbv hnw hbw hu heq
  apply translation_injective_fixed_total v w hv hw hl hk
  exact_mod_cast hxy

end CollatzFormal.GeneralG08

#print axioms CollatzFormal.GeneralG08.bounded_multiple_unique
#print axioms CollatzFormal.GeneralG08.bounded_affine_residue_unique
#print axioms CollatzFormal.GeneralG08.deleted_suffix_unique
