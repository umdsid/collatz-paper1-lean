import Mathlib
open scoped BigOperators
namespace CollatzFormal.GeneralG154
variable {ι : Type*}

/-- On a retained cell, the conditional exponential likelihood ratio has exactly
    the resolved ratio of masses. -/
theorem resolved_ratio (S : Finset ι) (p q : ι → ℝ)
    (hp : ∀ x ∈ S, p x ≠ 0) (hm : (∑ x ∈ S, p x) ≠ 0) :
    (∑ x ∈ S, (p x/(∑ y ∈ S, p y))*(q x/p x)) =
      (∑ x ∈ S, q x)/(∑ y ∈ S, p y) := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x hx
  field_simp [hp x hx, hm] <;> ring

/-- Finite telescoping of causal response. -/
theorem response_telescopes (C : ℕ → ℝ) (β : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, β*(C i-C (i+1))) = β*(C 0-C n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih]; ring

/-- A uniform entropy-density bound follows from the ground-state comparison. -/
theorem ground_energy_density (β h k S cap : ℝ) (hβ : 0 < β) (hh : 0 < h)
    (hG : β*h*(k-1) ≤ S) (hS : S ≤ cap) : k-1 ≤ cap/(β*h) := by
  apply (le_div_iff₀ (mul_pos hβ hh)).2
  nlinarith only [hG,hS]
end CollatzFormal.GeneralG154
#print axioms CollatzFormal.GeneralG154.resolved_ratio
#print axioms CollatzFormal.GeneralG154.response_telescopes
#print axioms CollatzFormal.GeneralG154.ground_energy_density
