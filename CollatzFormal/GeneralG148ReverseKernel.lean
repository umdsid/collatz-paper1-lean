import Mathlib
open scoped BigOperators
namespace CollatzFormal.GeneralG148
variable {ι : Type*}
noncomputable def adjoint (p : ι → ℝ) (M : ι → ι → ℝ) (y x : ι) : ℝ :=
  p x * M x y / p y

theorem adjoint_normalized (S : Finset ι) (p : ι → ℝ) (M : ι → ι → ℝ)
    (y : ι) (hp : p y ≠ 0) (hi : (∑ x ∈ S, p x * M x y) = p y) :
    (∑ x ∈ S, adjoint p M y x) = 1 := by
  unfold adjoint
  rw [← Finset.sum_div, hi, div_self hp]

theorem adjoint_nonneg (p : ι → ℝ) (M : ι → ι → ℝ) (x y : ι)
    (hx : 0 ≤ p x) (hy : 0 ≤ p y) (hm : 0 ≤ M x y) :
    0 ≤ adjoint p M y x := by
  unfold adjoint
  exact div_nonneg (mul_nonneg hx hm) hy

theorem adjoint_flow (p : ι → ℝ) (M : ι → ι → ℝ) (x y : ι) (hy : p y ≠ 0) :
    p y * adjoint p M y x = p x * M x y := by
  unfold adjoint
  field_simp [hy] <;> ring

theorem crooks_one_step_crossmul (p q : ι → ℝ) (M : ι → ι → ℝ) (x y : ι)
    (hy : q y ≠ 0) :
    (p x * M x y) * q x = (q y * adjoint q M y x) * p x := by
  rw [adjoint_flow q M x y hy]
  ring
end CollatzFormal.GeneralG148
#print axioms CollatzFormal.GeneralG148.adjoint_normalized
#print axioms CollatzFormal.GeneralG148.adjoint_nonneg
#print axioms CollatzFormal.GeneralG148.adjoint_flow
#print axioms CollatzFormal.GeneralG148.crooks_one_step_crossmul
