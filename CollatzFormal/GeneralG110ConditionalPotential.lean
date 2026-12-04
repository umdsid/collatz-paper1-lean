import CollatzFormal.GeneralG109HiddenFluctuations

open scoped BigOperators
namespace CollatzFormal.GeneralG110
open CollatzFormal.GeneralG105 CollatzFormal.GeneralG106
variable {ι : Type*}

/-- A cell is a retained finite set of microscopic states, not a reconstructed law. -/
noncomputable def potential (S : Finset ι) (b O : ι → ℝ) (t : ℝ) : ℝ :=
  Real.log (partition S b O t)

theorem cell_potential_response (S : Finset ι) (b O : ι → ℝ) (t : ℝ) (hS : S.Nonempty) :
    HasDerivAt (potential S b O) (mean S b O O t) t := by
  exact log_partition_response S b O t hS

theorem cell_potential_curvature (S : Finset ι) (b O : ι → ℝ) (t : ℝ) (hS : S.Nonempty) :
    HasDerivAt (deriv (potential S b O)) (variance S b O O t) t := by
  have he : deriv (potential S b O) = mean S b O O := by
    funext x
    exact (cell_potential_response S b O x hS).deriv
  rw [he]
  exact susceptibility S b O t hS

theorem cell_curvature_nonneg (S : Finset ι) (b O : ι → ℝ) (t : ℝ) (hS : S.Nonempty) :
    0 ≤ deriv (deriv (potential S b O)) t := by
  rw [(cell_potential_curvature S b O t hS).deriv]
  exact variance_nonneg S b O O t hS

/-- Strictly positive Gibbs weights make zero variance a support-level statement
for the selected observable (not for future transitions). -/
theorem zero_variance_constant_on_cell (S : Finset ι) (b O F : ι → ℝ) (t : ℝ)
    (hS : S.Nonempty) (hz : variance S b O F t = 0) :
    ∀ i ∈ S, F i = mean S b O F t := by
  rw [variance_centered S b O F t hS] at hz
  let m := mean S b O F t
  let f : ι → ℝ := fun i => (F i-m)^2 * Real.exp (b i+t*O i)
  have hZ := (partition_pos S b O t hS).ne'
  change (∑ i ∈ S, f i) / partition S b O t = 0 at hz
  have hsum : (∑ i ∈ S, f i) = 0 := by
    calc
      _ = ((∑ i ∈ S, f i) / partition S b O t) * partition S b O t :=
        (div_mul_cancel₀ _ hZ).symm
      _ = 0 := by rw [hz, zero_mul]
  have hn : ∀ i ∈ S, 0 ≤ f i := by
    intro i hi
    exact mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
  intro i hi
  have hle : f i ≤ ∑ j ∈ S, f j := Finset.single_le_sum hn hi
  rw [hsum] at hle
  have hzero : f i = 0 := le_antisymm hle (hn i hi)
  have hp : Real.exp (b i+t*O i) ≠ 0 := (Real.exp_pos _).ne'
  change (F i-m)^2 * Real.exp (b i+t*O i) = 0 at hzero
  have hs : (F i-m)^2 = 0 := (mul_eq_zero.mp hzero).resolve_right hp
  have hf : F i-m = 0 := by
    by_contra hne
    exact (pow_ne_zero 2 hne) hs
  exact sub_eq_zero.mp hf
end CollatzFormal.GeneralG110

#print axioms CollatzFormal.GeneralG110.cell_potential_response
#print axioms CollatzFormal.GeneralG110.cell_potential_curvature
#print axioms CollatzFormal.GeneralG110.cell_curvature_nonneg
#print axioms CollatzFormal.GeneralG110.zero_variance_constant_on_cell
