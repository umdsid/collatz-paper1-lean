import Mathlib
open scoped BigOperators
namespace CollatzFormal.GeneralG150

/-- At a centered maximum, the budget of a suffix dominates each of its prefixes. -/
theorem centered_prefix (S : ℕ → ℝ) (i j e : ℕ)
    (h : S j ≤ S e) : S j-S i ≤ S e-S i := by linarith

theorem budget_increment (g h k a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (hk : k*h ≤ g) : 0 < g-k*h+a*h := by
  have hp := mul_pos ha hh
  linarith

theorem cost_dominates_budget (m g h k J c theta s : ℝ)
    (hs : s = c*g) (hθ : c*h ≤ theta) (hex : 0 ≤ J-k*m) :
    c*(m*g+h*(J-k*m)) ≤ m*s+theta*(J-k*m) := by
  have hh := mul_le_mul_of_nonneg_right hθ hex
  rw [hs]
  nlinarith only [hh]

theorem numerator_sum_budget {ι : Type*} (S : Finset ι) (x : ι → ℝ) (L : ℝ)
    (hx : ∀ i ∈ S, x i ≤ L) :
    (∑ i ∈ S, Real.exp (x i)) ≤ (S.card : ℝ)*Real.exp L := by
  calc
    _ ≤ ∑ _i ∈ S, Real.exp L := Finset.sum_le_sum (fun i hi => Real.exp_le_exp.mpr (hx i hi))
    _ = _ := by simp [nsmul_eq_mul]
end CollatzFormal.GeneralG150
#print axioms CollatzFormal.GeneralG150.centered_prefix
#print axioms CollatzFormal.GeneralG150.budget_increment
#print axioms CollatzFormal.GeneralG150.cost_dominates_budget
#print axioms CollatzFormal.GeneralG150.numerator_sum_budget
