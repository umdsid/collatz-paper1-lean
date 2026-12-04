import Mathlib
open scoped BigOperators

namespace CollatzFormal.GeneralG101

/-- A change in affine fixed point gives a driven displacement equation. -/
theorem switching_step (x y q q' lam c : ℝ)
    (hy : y=lam*x+c) (hq : c=(1-lam)*q) :
    y-q'=lam*(x-q)+(q-q') := by
  rw [hy,hq]
  ring

theorem discount_step (z z' q q' lam L L' : ℝ)
    (hz : z'=lam*z+(q-q')) (hL : L'=lam*L)
    (h0 : L ≠ 0) (h1 : lam ≠ 0) :
    z'/L'=z/L+(q-q')/L' := by
  rw [hz,hL]
  field_simp [h0,h1] <;> ring

/-- The accumulated discounted work, with exact prefix scales. -/
noncomputable def work (q L : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => work q L n+(q n-q (n+1))/L (n+1)

theorem work_cocycle (z q lam L : ℕ → ℝ)
    (hz : ∀ j, z (j+1)=lam j*z j+(q j-q (j+1)))
    (hL : ∀ j, L (j+1)=lam j*L j)
    (h0 : ∀ j, L j ≠ 0) (hlam : ∀ j, lam j ≠ 0) (n : ℕ) :
    z n/L n=z 0/L 0+work q L n := by
  induction n with
  | zero => simp [work]
  | succ n ih =>
    rw [work,discount_step _ _ _ _ _ _ _ (hz n) (hL n) (h0 n) (hlam n),ih]
    ring

/-- The unweighted switching term is only a boundary coboundary. -/
theorem signed_telescope (q : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, (q j-q (j+1)))=q 0-q n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih] <;> ring

/-- Normalized affine intercept composition: an exact semidirect cocycle. -/
theorem normalized_intercept (A B C A' C' : ℝ) (hA : A ≠ 0) (hA' : A' ≠ 0) :
    (A'*C+B*C')/(A'*A)=C/A+(B/A)*(C'/A') := by
  field_simp [hA,hA'] <;> ring

end CollatzFormal.GeneralG101

#print axioms CollatzFormal.GeneralG101.switching_step
#print axioms CollatzFormal.GeneralG101.discount_step
#print axioms CollatzFormal.GeneralG101.work_cocycle
#print axioms CollatzFormal.GeneralG101.signed_telescope
#print axioms CollatzFormal.GeneralG101.normalized_intercept
