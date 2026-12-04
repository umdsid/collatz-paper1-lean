import CollatzFormal.GeneralG12ExactCylinders

namespace CollatzFormal.GeneralG13
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG11

def signedGap (w : List ℕ) : ℤ := (3:ℤ)^w.length-(2:ℤ)^(valuationTotal w)

theorem three_power_one_plus_even (r : ℕ) : ∃ z : ℤ, (3:ℤ)^r = 1+2*z := by
  induction r with
  | zero => exact ⟨0,by norm_num⟩
  | succ r ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨1+3*z,?_⟩
    rw [pow_succ,hz]
    ring

/-- Explicit inverse of two modulo every divisor of a nondegenerate gap. -/
theorem gap_two_unit (r K : ℕ) (d : ℤ) (hK : 0 < K)
    (hd : d ∣ (3:ℤ)^r-(2:ℤ)^K) : ∃ i j : ℤ, i*2 = 1+d*j := by
  obtain ⟨c,hc⟩ := hd
  obtain ⟨z,hz⟩ := three_power_one_plus_even r
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hK)
  refine ⟨(2:ℤ)^k-z,-c,?_⟩
  rw [hz,pow_succ] at hc
  nlinarith only [hc]

/-- Explicit inverse of three, from the squared power of two. -/
theorem gap_three_unit (r K : ℕ) (d : ℤ) (hr : 0 < r)
    (hd : d ∣ (3:ℤ)^r-(2:ℤ)^K) : ∃ i j : ℤ, i*3 = 1+d*j := by
  obtain ⟨c,hc⟩ := hd
  obtain ⟨z,hz⟩ := two_power_square_mod_three K
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  have hp : (3:ℤ)^k*3 = (2:ℤ)^K+d*c := by rw [pow_succ] at hc; nlinarith only [hc]
  refine ⟨(3:ℤ)^k*(2:ℤ)^K-z,c*(2:ℤ)^K,?_⟩
  calc
    _ = ((3:ℤ)^k*3)*(2:ℤ)^K-3*z := by ring
    _ = ((2:ℤ)^K+d*c)*(2:ℤ)^K-3*z := by rw [hp]
    _ = (2:ℤ)^K*(2:ℤ)^K+d*(c*(2:ℤ)^K)-3*z := by ring
    _ = _ := by rw [hz]; ring

theorem unit_power (d b i j : ℤ) (k : ℕ) (hu : i*b = 1+d*j) :
    ∃ v z : ℤ, v*b^k = 1+d*z := by
  induction k with
  | zero => exact ⟨1,0,by simp⟩
  | succ k ih =>
    obtain ⟨v,z,hz⟩ := ih
    refine ⟨v*i,z+j+d*z*j,?_⟩
    calc
      _ = (v*b^k)*(i*b) := by rw [pow_succ]; ring
      _ = _ := by rw [hz,hu]; ring

theorem cancel_unit_divisibility (d b i j x : ℤ) (hu : i*b = 1+d*j) :
    d ∣ b*x ↔ d ∣ x := by
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨i*z-j*x,?_⟩
    calc
      x = (i*b)*x-d*j*x := by rw [hu]; ring
      _ = i*(b*x)-d*j*x := by ring
      _ = _ := by rw [hz]; ring
  · rintro ⟨z,hz⟩
    exact ⟨b*z,by rw [hz]; ring⟩

end CollatzFormal.GeneralG13

#print axioms CollatzFormal.GeneralG13.three_power_one_plus_even
#print axioms CollatzFormal.GeneralG13.gap_two_unit
#print axioms CollatzFormal.GeneralG13.gap_three_unit
#print axioms CollatzFormal.GeneralG13.unit_power
#print axioms CollatzFormal.GeneralG13.cancel_unit_divisibility
