import CollatzFormal.GeneralG82SurvivorConcentration

open scoped BigOperators
namespace CollatzFormal.GeneralG83
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG29 CollatzFormal.GeneralG31
open CollatzFormal.GeneralG74 CollatzFormal.GeneralG82

/-- A word indexed by its unique exponent-total sector. -/
abbrev State := Σ _ : ℕ, List ℕ

noncomputable def states (r : ℕ) : Finset State :=
  (Finset.range (2*r+1)).sigma (survivorWords r)

def exponent (i : State) : ℝ := (i.1 : ℝ)
noncomputable def logDenominator (i : State) : ℝ :=
  Real.log (denominator i.2 : ℝ)

theorem state_word_total (r : ℕ) (i : State) (hi : i ∈ states r) :
    valuationTotal i.2 = i.1 := by
  classical
  have hm := (Finset.mem_sigma.mp hi).2
  exact ((survivorWords_mem r i.1 i.2).mp hm).2.1

theorem state_weight_eq (r : ℕ) (i : State) (hi : i ∈ states r) (beta t : ℝ) :
    Real.exp (-beta*exponent i*Real.log 2+t*logDenominator i) = weight beta t i.2 := by
  have h := state_word_total r i hi
  unfold exponent logDenominator weight
  rw [h]

theorem survivor_joint_partition (r : ℕ) (beta t : ℝ) :
    jointPartition (states r) exponent logDenominator beta t = survivorPartition r beta t := by
  classical
  unfold jointPartition
  calc
    _ = ∑ i ∈ states r, weight beta t i.2 := by
      apply Finset.sum_congr rfl
      intro i hi
      exact state_weight_eq r i hi beta t
    _ = _ := by
      unfold states survivorPartition survivorSector partition
      first | rw [Finset.sum_sigma] | simp [Finset.sum_sigma]

theorem survivor_states_nonempty (r : ℕ) : (states (r+1)).Nonempty := by
  classical
  by_contra hn
  have he : states (r+1) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
  have h := survivor_ground_lower r 1 0
  rw [← survivor_joint_partition, he] at h
  have hp : 0 < Real.exp (-(1:ℝ)*((r+1:ℕ):ℝ)*Real.log 2) := Real.exp_pos _
  simp only [jointPartition, Finset.sum_empty] at h
  exact (not_le_of_gt hp) h

theorem survivor_joint_pressure (r : ℕ) (beta t : ℝ) :
    jointPressure (r:ℝ) (states r) exponent logDenominator beta t =
      survivorPressure r beta t := by
  unfold jointPressure survivorPressure
  rw [survivor_joint_partition]

noncomputable def gibbs (r : ℕ) (E : Finset State) (beta t : ℝ) : ℝ :=
  jointPartition E exponent logDenominator beta t /
    jointPartition (states r) exponent logDenominator beta t

theorem gibbs_full (r : ℕ) (beta t : ℝ) : gibbs (r+1) (states (r+1)) beta t = 1 := by
  unfold gibbs
  exact div_self (jointPartition_pos _ _ _ _ _ (survivor_states_nonempty r)).ne'

theorem gibbs_nonneg (r : ℕ) (E : Finset State) (beta t : ℝ) :
    0 ≤ gibbs r E beta t := by
  unfold gibbs jointPartition
  apply div_nonneg <;> exact Finset.sum_nonneg (fun _ _ => Real.exp_nonneg _)

theorem gibbs_le_one (r : ℕ) (E : Finset State) (beta t : ℝ) (hE : E ⊆ states (r+1)) :
    gibbs (r+1) E beta t ≤ 1 := by
  unfold gibbs
  apply (div_le_iff₀ (jointPartition_pos _ _ _ _ _ (survivor_states_nonempty r))).2
  rw [one_mul]
  unfold jointPartition
  exact Finset.sum_le_sum_of_subset_of_nonneg hE (fun _ _ _ => Real.exp_nonneg _)

end CollatzFormal.GeneralG83

#print axioms CollatzFormal.GeneralG83.state_word_total
#print axioms CollatzFormal.GeneralG83.state_weight_eq
#print axioms CollatzFormal.GeneralG83.survivor_joint_partition
#print axioms CollatzFormal.GeneralG83.survivor_states_nonempty
#print axioms CollatzFormal.GeneralG83.survivor_joint_pressure
#print axioms CollatzFormal.GeneralG83.gibbs_full
#print axioms CollatzFormal.GeneralG83.gibbs_nonneg
#print axioms CollatzFormal.GeneralG83.gibbs_le_one
