import Mathlib
open scoped BigOperators

namespace CollatzFormal.GeneralG137

variable {ι : Type*}

/-- Centered-square proof of the finite occupancy bound. -/
theorem occupancy_square (S : Finset ι) (f : ι → ℝ) (hS : S.Nonempty) :
    (∑ i ∈ S, f i)^2 ≤ (S.card : ℝ)*(∑ i ∈ S, (f i)^2) := by
  let M : ℝ := S.card
  let N : ℝ := ∑ i ∈ S, f i
  let T : ℝ := ∑ i ∈ S, (f i)^2
  have hmN : 0 < S.card := Finset.card_pos.mpr hS
  have hm : 0 < M := by
    dsimp [M]
    exact_mod_cast hmN
  have hs : 0 ≤ ∑ i ∈ S, (M*f i-N)^2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg (M*f i-N))
  have he : (∑ i ∈ S, (M*f i-N)^2) = M*(M*T-N^2) := by
    calc
      _ = ∑ i ∈ S, (M^2*(f i)^2-(2*M*N)*f i+N^2) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = M^2*T-(2*M*N)*N+M*N^2 := by
        simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,
          ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, M, N, T]
      _ = _ := by ring
  rw [he] at hs
  change N^2 ≤ M*T
  by_contra h
  have hn : M*T-N^2 < 0 := sub_neg.mpr (lt_of_not_ge h)
  have hh := mul_neg_of_pos_of_neg hm hn
  linarith

/-- If C counts unordered pairs in common states and N is the total
occupancy, the finite collision lower bound follows. The combinatorial
pair-count identity is retained as an explicit premise. -/
theorem collision_lower (S : Finset ι) (f : ι → ℝ) (N C : ℝ)
    (hS : S.Nonempty) (hN : N=∑ i ∈ S, f i)
    (hC : 2*C+N=∑ i ∈ S, (f i)^2) :
    N^2 ≤ (S.card : ℝ)*(2*C+N) := by
  calc
    N^2 = (∑ i ∈ S, f i)^2 := by rw [hN]
    _ ≤ (S.card : ℝ)*(∑ i ∈ S, (f i)^2) := occupancy_square S f hS
    _ = _ := by rw [← hC]

end CollatzFormal.GeneralG137

#print axioms CollatzFormal.GeneralG137.occupancy_square
#print axioms CollatzFormal.GeneralG137.collision_lower
