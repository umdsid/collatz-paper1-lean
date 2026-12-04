import Mathlib
open scoped BigOperators
namespace CollatzFormal.GeneralG145
variable {ι : Type*}
noncomputable def energy (S : Finset ι) (p H : ι → ℝ) : ℝ := ∑ i ∈ S, p i * H i

theorem energy_balance (S : Finset ι) (p q H J : ι → ℝ) :
    energy S q J - energy S p H =
      (∑ i ∈ S, p i * (J i - H i)) + (∑ i ∈ S, (q i - p i) * J i) := by
  unfold energy
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem field_work (S : Finset ι) (p E A : ι → ℝ) (f g : ℝ) :
    (∑ i ∈ S, p i * ((E i - g * A i) - (E i - f * A i))) =
      -(g-f) * (∑ i ∈ S, p i * A i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem ground_bound (h K r A f : ℝ) (hh : 0 < h) (hK : r ≤ K)
    (hA : 0 ≤ A) (hf : f ≤ 0) : h*r ≤ h*K-f*A := by
  have h1 := mul_le_mul_of_nonneg_left hK hh.le
  have h2 := mul_nonpos_of_nonpos_of_nonneg hf hA
  linarith

theorem ground_unique_energy (h K r A f : ℝ) (hh : 0 < h) (hK : r ≤ K)
    (hA : 0 ≤ A) (hf : f ≤ 0) (he : h*K-f*A = h*r) : K = r := by
  by_contra hn
  have hlt : r < K := lt_of_le_of_ne hK (Ne.symm hn)
  have h1 := mul_lt_mul_of_pos_left hlt hh
  have h2 := mul_nonpos_of_nonpos_of_nonneg hf hA
  linarith
end CollatzFormal.GeneralG145
#print axioms CollatzFormal.GeneralG145.energy_balance
#print axioms CollatzFormal.GeneralG145.field_work
#print axioms CollatzFormal.GeneralG145.ground_bound
#print axioms CollatzFormal.GeneralG145.ground_unique_energy
