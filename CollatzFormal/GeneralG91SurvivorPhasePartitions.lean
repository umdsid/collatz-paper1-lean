import CollatzFormal.GeneralG90SurvivorCoexistenceSuppression
import CollatzFormal.GeneralG84SurvivorActualTails

open scoped BigOperators
namespace CollatzFormal.GeneralG91
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG21 CollatzFormal.GeneralG29
open CollatzFormal.GeneralG44 CollatzFormal.GeneralG47 CollatzFormal.GeneralG67
open CollatzFormal.GeneralG49 CollatzFormal.GeneralG59 CollatzFormal.GeneralG63
open CollatzFormal.GeneralG65 CollatzFormal.GeneralG69 CollatzFormal.GeneralG72 CollatzFormal.GeneralG73
open CollatzFormal.GeneralG74 CollatzFormal.GeneralG82 CollatzFormal.GeneralG83
open CollatzFormal.GeneralG89 CollatzFormal.GeneralG90

noncomputable def lowStates (r : ℕ) (eps : ℝ) : Finset State := by
  classical
  exact (states r).filter (fun i => logDenominator i < (r:ℝ)*eps)

noncomputable def highStates (r : ℕ) (eps : ℝ) : Finset State := by
  classical
  exact (states r).filter (fun i => (r:ℝ)*(Real.log 3-eps) < logDenominator i)

noncomputable def otherStates (r : ℕ) (E : Finset State) : Finset State := by
  classical
  exact (states r).filter (fun i => i ∉ E)

noncomputable def phaseZ (E : Finset State) (beta t : ℝ) : ℝ :=
  jointPartition E exponent logDenominator beta t

theorem low_mem (r : ℕ) (eps : ℝ) (i : State) :
    i ∈ lowStates r eps ↔ i ∈ states r ∧ logDenominator i < (r:ℝ)*eps := by
  classical
  unfold lowStates
  exact Finset.mem_filter

theorem high_mem (r : ℕ) (eps : ℝ) (i : State) :
    i ∈ highStates r eps ↔ i ∈ states r ∧ (r:ℝ)*(Real.log 3-eps) < logDenominator i := by
  classical
  unfold highStates
  exact Finset.mem_filter

theorem other_mem (r : ℕ) (E : Finset State) (i : State) :
    i ∈ otherStates r E ↔ i ∈ states r ∧ i ∉ E := by
  classical
  unfold otherStates
  exact Finset.mem_filter

/-- The actual reduced denominator is confined to the macroscopic interval. -/
theorem state_log_bounds (r : ℕ) (i : State) (hi : i ∈ states (r+1)) :
    0 ≤ logDenominator i ∧ logDenominator i ≤ ((r+1:ℕ):ℝ)*Real.log 3 := by
  classical
  have hw := (Finset.mem_sigma.mp hi).2
  have hf := survivor_fixed_mem (r+1) i.1 i.2 hw
  obtain ⟨hl,ht,hp⟩ := (fixedWords_mem _ _ _).mp hf
  have hge := positive_total_ge_length i.2 hp
  rw [hl,ht] at hge
  have hK : 0 < i.1 := by omega
  have hq : 0 < denominator i.2 := denominator_pos i.2 (by omega)
  have hle : denominator i.2 ≤ fixedGap (r+1) i.1 := by
    rw [← fixed_gap_eq (r+1) i.1 i.2 hf]
    exact denominator_le_gap i.2
  have hlog := Real.log_le_log (by exact_mod_cast hq : 0 < (denominator i.2:ℝ))
    (by exact_mod_cast hle : (denominator i.2:ℝ) ≤ (fixedGap (r+1) i.1:ℝ))
  have hg := fixedGap_log_max_upper (r+1) i.1 hK
  rw [max_eq_left (survivor_total (r+1) i.1 i.2 hw)] at hg
  exact ⟨Real.log_nonneg (by exact_mod_cast (show 1 ≤ denominator i.2 by omega)), hlog.trans hg⟩

theorem phaseZ_nonneg (E : Finset State) (beta t : ℝ) : 0 ≤ phaseZ E beta t := by
  unfold phaseZ jointPartition
  exact Finset.sum_nonneg (fun _ _ => Real.exp_nonneg _)

theorem gibbs_mono (r : ℕ) (E F : Finset State) (beta t : ℝ) (hEF : E ⊆ F) :
    gibbs r E beta t ≤ gibbs r F beta t := by
  unfold gibbs
  apply div_le_div_of_nonneg_right
  · unfold jointPartition
    exact Finset.sum_le_sum_of_subset_of_nonneg hEF (fun _ _ _ => Real.exp_nonneg _)
  · exact phaseZ_nonneg (states r) beta t

theorem complement_mass (r : ℕ) (E : Finset State) (beta t : ℝ) (hE : E ⊆ states (r+1)) :
    gibbs (r+1) E beta t + gibbs (r+1) (otherStates (r+1) E) beta t = 1 := by
  classical
  have heq : (states (r+1)).filter (fun i => i ∈ E) = E := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hE h,h⟩⟩
  have hp : phaseZ E beta t + phaseZ (otherStates (r+1) E) beta t = phaseZ (states (r+1)) beta t := by
    have hfirst : phaseZ E beta t = phaseZ ((states (r+1)).filter (fun i => i ∈ E)) beta t := by rw [heq]
    rw [hfirst]
    unfold phaseZ jointPartition otherStates
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : i ∈ E <;> simp [h,hi]
  unfold gibbs
  rw [← add_div]
  change (phaseZ E beta t + phaseZ (otherStates (r+1) E) beta t) / phaseZ (states (r+1)) beta t = 1
  rw [hp]
  exact div_self (jointPartition_pos _ _ _ _ _ (survivor_states_nonempty r)).ne'

theorem phase_mass_decomp (r : ℕ) (eps beta t : ℝ) (he : 2*eps ≤ Real.log 3) :
    gibbs (r+1) (lowStates (r+1) eps) beta t +
    gibbs (r+1) (highStates (r+1) eps) beta t +
    gibbs (r+1) (interiorStates (r+1) eps) beta t = 1 := by
  classical
  have hm : interiorStates (r+1) eps = (states (r+1)).filter (fun i =>
      ((r+1:ℕ):ℝ)*eps ≤ logDenominator i ∧
      logDenominator i ≤ ((r+1:ℕ):ℝ)*(Real.log 3-eps)) := by
    ext i
    rw [interiorStates_mem, Finset.mem_filter]
  have hcut : ((r+1:ℕ):ℝ)*eps ≤ ((r+1:ℕ):ℝ)*(Real.log 3-eps) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hp : phaseZ (lowStates (r+1) eps) beta t + phaseZ (highStates (r+1) eps) beta t +
      phaseZ (interiorStates (r+1) eps) beta t = phaseZ (states (r+1)) beta t := by
    rw [hm]
    unfold phaseZ jointPartition lowStates highStates
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Nat.cast_add, Nat.cast_one] at hcut ⊢
    by_cases hlo : logDenominator i < ((r:ℝ)+1)*eps
    · have hhi : ¬ ((r:ℝ)+1)*(Real.log 3-eps) < logDenominator i := by linarith
      have hm' : ¬ (((r:ℝ)+1)*eps ≤ logDenominator i ∧
          logDenominator i ≤ ((r:ℝ)+1)*(Real.log 3-eps)) :=
        fun h => (not_le.mpr hlo) h.1
      simp only [if_pos hlo, if_neg hhi, if_neg hm', add_zero]
    · by_cases hhi : ((r:ℝ)+1)*(Real.log 3-eps) < logDenominator i
      · have hm' : ¬ (((r:ℝ)+1)*eps ≤ logDenominator i ∧
            logDenominator i ≤ ((r:ℝ)+1)*(Real.log 3-eps)) :=
          fun h => (not_le.mpr hhi) h.2
        simp only [if_neg hlo, if_pos hhi, if_neg hm', zero_add, add_zero]
      · have hm' : ((r:ℝ)+1)*eps ≤ logDenominator i ∧
            logDenominator i ≤ ((r:ℝ)+1)*(Real.log 3-eps) :=
          ⟨le_of_not_gt hlo, le_of_not_gt hhi⟩
        simp only [if_neg hlo, if_neg hhi, if_pos hm', zero_add]
  unfold gibbs
  rw [← add_div, ← add_div]
  change (phaseZ (lowStates (r+1) eps) beta t + phaseZ (highStates (r+1) eps) beta t +
    phaseZ (interiorStates (r+1) eps) beta t) / phaseZ (states (r+1)) beta t = 1
  rw [hp]
  exact div_self (jointPartition_pos _ _ _ _ _ (survivor_states_nonempty r)).ne'

end CollatzFormal.GeneralG91

#print axioms CollatzFormal.GeneralG91.low_mem
#print axioms CollatzFormal.GeneralG91.high_mem
#print axioms CollatzFormal.GeneralG91.other_mem
#print axioms CollatzFormal.GeneralG91.state_log_bounds
#print axioms CollatzFormal.GeneralG91.phaseZ_nonneg
#print axioms CollatzFormal.GeneralG91.gibbs_mono
#print axioms CollatzFormal.GeneralG91.complement_mass
#print axioms CollatzFormal.GeneralG91.phase_mass_decomp
