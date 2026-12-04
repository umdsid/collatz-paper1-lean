import CollatzFormal.GeneralG01AffineWords

namespace CollatzFormal.GeneralG10
open CollatzFormal.GeneralG01

/-- A guarded word follows exact signed integral odd-to-odd steps. -/
def Guarded : List ℕ → ℤ → ℤ → Prop
  | [], n, x => x = n
  | a :: w, n, x => 0 < a ∧ ∃ m : ℤ,
      m % 2 = 1 ∧ 3*n+1 = (2:ℤ)^a*m ∧ Guarded w m x

theorem guarded_affine (w : List ℕ) (n x : ℤ) (hguard : Guarded w n x) :
    (2:ℤ)^(valuationTotal w)*x = (3:ℤ)^w.length*n + (translation w : ℤ) := by
  induction w generalizing n x with
  | nil =>
    change x = n at hguard
    simpa [valuationTotal, translation] using hguard
  | cons a w ih =>
    change 0 < a ∧ ∃ m : ℤ, m % 2 = 1 ∧ 3*n+1 = (2:ℤ)^a*m ∧ Guarded w m x at hguard
    obtain ⟨_, m, _, hstep, htail⟩ := hguard
    have hrest := ih m x htail
    calc
      (2:ℤ)^(valuationTotal (a::w))*x = (2:ℤ)^a*((2:ℤ)^(valuationTotal w)*x) := by
        simp only [valuationTotal, pow_add]; ring
      _ = (2:ℤ)^a*((3:ℤ)^w.length*m + (translation w : ℤ)) := by rw [hrest]
      _ = (3:ℤ)^w.length*((2:ℤ)^a*m) + (2:ℤ)^a*(translation w : ℤ) := by ring
      _ = (3:ℤ)^w.length*(3*n+1) + (2:ℤ)^a*(translation w : ℤ) := by rw [← hstep]
      _ = (3:ℤ)^(a::w).length*n + (translation (a::w) : ℤ) := by
        simp only [List.length_cons, translation, pow_succ]
        push_cast
        ring

theorem guarded_terminal_unique (w : List ℕ) (n x y : ℤ)
    (hx : Guarded w n x) (hy : Guarded w n y) : x = y := by
  have h := (guarded_affine w n x hx).trans (guarded_affine w n y hy).symm
  have hp : 0 < (2:ℤ)^(valuationTotal w) := by positivity
  have hz : (2:ℤ)^(valuationTotal w)*(x-y) = 0 := by nlinarith only [h]
  rcases mul_eq_zero.mp hz with hzero | hzero
  · exact (ne_of_gt hp hzero).elim
  · omega

end CollatzFormal.GeneralG10

#print axioms CollatzFormal.GeneralG10.guarded_affine
#print axioms CollatzFormal.GeneralG10.guarded_terminal_unique
