import CollatzFormal.GeneralG01AffineWords

namespace CollatzFormal.GeneralG17
open CollatzFormal.GeneralG01

/-- Exact arithmetic term envelope: if every scaled affine summand is
bounded by B, the scaled translation is bounded by length times B. -/
theorem translation_envelope (w : List ℕ) (t B : ℕ)
    (hb : ∀ j < w.length,
      t * 3^(w.length-1-j) * 2^(valuationTotal (w.take j)) ≤ B) :
    t * translation w ≤ w.length * B := by
  induction w generalizing t with
  | nil => simp [translation]
  | cons a w ih =>
    have hhead := hb 0 (by simp)
    have hh : t * 3^w.length ≤ B := by
      simpa [valuationTotal] using hhead
    have ht : ∀ j < w.length,
        (t*2^a) * 3^(w.length-1-j) * 2^(valuationTotal (w.take j)) ≤ B := by
      intro j hj
      have h := hb (j+1) (by simp; omega)
      have he : (a::w).length-1-(j+1) = w.length-1-j := by simp; omega
      rw [he] at h
      have hv : valuationTotal ((a::w).take (j+1)) = a + valuationTotal (w.take j) := by
        simp [List.take, valuationTotal]
      rw [hv, pow_add] at h
      convert h using 1 <;> ring
    have htail := ih (t*2^a) ht
    calc
      t * translation (a::w) = t*3^w.length + (t*2^a)*translation w := by
        simp only [translation]; ring
      _ ≤ B + w.length*B := Nat.add_le_add hh htail
      _ = (a::w).length*B := by simp; ring

/-- Exponential cost domination of the affine summand exponent. -/
theorem suffix_exponent_bound (l j m g kh excess pref : ℝ)
    (hj : 0 ≤ j) (hjl : j ≤ l) (hg : g ≤ m) (hk : kh ≤ m)
    (hp : pref ≤ j*kh+excess) :
    (l-j)*g+pref ≤ l*m+excess := by
  have h1 := mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hjl)
  have h2 := mul_le_mul_of_nonneg_left hk hj
  linarith

end CollatzFormal.GeneralG17

#print axioms CollatzFormal.GeneralG17.translation_envelope
#print axioms CollatzFormal.GeneralG17.suffix_exponent_bound
