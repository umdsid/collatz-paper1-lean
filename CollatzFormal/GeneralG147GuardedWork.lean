import CollatzFormal.GeneralG146JarzynskiQuench
import Mathlib
open scoped BigOperators
namespace CollatzFormal.GeneralG147
open CollatzFormal.GeneralG146
variable {ι : Type*}

theorem forward_guarded (X C : Finset ι) (H J : ι → ℝ) (β : ℝ) :
    (∑ i ∈ C, (Real.exp (-β * H i) / Z X H β) *
      Real.exp (-β * (J i-H i))) = Z C J β / Z X H β := by
  change (∑ i ∈ C, (Real.exp (-β * H i) / Z X H β) *
      Real.exp (-β * (J i-H i))) = (∑ i ∈ C, Real.exp (-β * J i)) / Z X H β
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  calc
    _ = (Real.exp (-β * H i) * Real.exp (-β * (J i-H i))) / (Z X H β) := by ring
    _ = _ := by rw [exponential_quench]

theorem reverse_guarded (X C : Finset ι) (H J : ι → ℝ) (β : ℝ)
    (hX : X.Nonempty) (hC : C.Nonempty) :
    (Z C J β / Z X H β) *
      (∑ i ∈ C, (Real.exp (-β * J i) / Z C J β) *
        Real.exp (-β * (H i-J i))) = Z C H β / Z X H β := by
  rw [forward_guarded C C J H β]
  have hx := (Z_pos X H β hX).ne'
  have hc := (Z_pos C J β hC).ne'
  field_simp [hx, hc] <;> ring

theorem compatibility_mass_le_one (X C : Finset ι) (H : ι → ℝ) (β : ℝ)
    (hC : C ⊆ X) (hX : X.Nonempty) : Z C H β / Z X H β ≤ 1 := by
  apply (div_le_iff₀ (Z_pos X H β hX)).2
  rw [one_mul]
  unfold Z
  exact Finset.sum_le_sum_of_subset_of_nonneg hC (fun i _ _ => (Real.exp_pos _).le)
end CollatzFormal.GeneralG147
#print axioms CollatzFormal.GeneralG147.forward_guarded
#print axioms CollatzFormal.GeneralG147.reverse_guarded
#print axioms CollatzFormal.GeneralG147.compatibility_mass_le_one
