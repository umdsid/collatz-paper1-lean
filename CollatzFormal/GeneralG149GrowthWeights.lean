import Mathlib
open scoped BigOperators
namespace CollatzFormal.GeneralG149
variable {ι : Type*}

theorem growth_cancel (b0 b1 p Z : ℝ) (hb : b0 ≠ 0) (hp : p ≠ 0) (hz : Z ≠ 0) :
    (b0 / Z * p) * (b1 / (b0 * p)) = b1 / Z := by
  field_simp [hb, hp, hz] <;> ring

theorem growth_two_step (b0 b1 b2 p q : ℝ) (hb : b1 ≠ 0) (h0 : b0 ≠ 0)
    (hp : p ≠ 0) (hq : q ≠ 0) :
    (b1 / (b0*p)) * (b2 / (b1*q)) = b2 / (b0*p*q) := by
  field_simp [hb, h0, hp, hq] <;> ring

theorem final_path_sum (S : Finset ι) (b0 b1 p : ι → ℝ) (Z : ℝ)
    (hb : ∀ i ∈ S, b0 i ≠ 0) (hp : ∀ i ∈ S, p i ≠ 0) (hz : Z ≠ 0) :
    (∑ i ∈ S, (b0 i / Z * p i) * (b1 i / (b0 i*p i))) =
      (∑ i ∈ S, b1 i) / Z := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  exact growth_cancel (b0 i) (b1 i) (p i) Z (hb i hi) (hp i hi) hz

theorem interaction_split (E1 E2 A1 A2 A12 f : ℝ) :
    E1+E2-f*A12 = (E1-f*A1)+(E2-f*A2)-f*(A12-A1-A2) := by ring
end CollatzFormal.GeneralG149
#print axioms CollatzFormal.GeneralG149.growth_cancel
#print axioms CollatzFormal.GeneralG149.growth_two_step
#print axioms CollatzFormal.GeneralG149.final_path_sum
#print axioms CollatzFormal.GeneralG149.interaction_split
