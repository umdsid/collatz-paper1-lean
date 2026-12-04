import CollatzFormal.GeneralG89SurvivorRestrictedDivisors

open scoped BigOperators
namespace CollatzFormal.GeneralG90
open CollatzFormal.GeneralG31 CollatzFormal.GeneralG44 CollatzFormal.GeneralG59
open CollatzFormal.GeneralG67 CollatzFormal.GeneralG72 CollatzFormal.GeneralG74
open CollatzFormal.GeneralG80 CollatzFormal.GeneralG81 CollatzFormal.GeneralG82
open CollatzFormal.GeneralG83 CollatzFormal.GeneralG86 CollatzFormal.GeneralG87
open CollatzFormal.GeneralG89

noncomputable def interiorStates (r : ℕ) (eps : ℝ) : Finset State :=
  (Finset.range (2*r+1)).sigma (fun K => restrictedWords r K eps)

theorem interiorStates_mem (r : ℕ) (eps : ℝ) (i : State) :
    i ∈ interiorStates r eps ↔ i ∈ states r ∧
      (r:ℝ)*eps ≤ logDenominator i ∧
      logDenominator i ≤ (r:ℝ)*(Real.log 3-eps) := by
  classical
  unfold interiorStates states logDenominator
  rw [Finset.mem_sigma,Finset.mem_sigma,restrictedWords_mem]
  tauto

theorem interior_partition (r : ℕ) (eps beta t : ℝ) :
    jointPartition (interiorStates r eps) exponent logDenominator beta t =
      ∑ K ∈ Finset.range (2*r+1), partition (restrictedWords r K eps) beta t := by
  classical
  unfold jointPartition
  calc
    _ = ∑ i ∈ interiorStates r eps, weight beta t i.2 := by
      apply Finset.sum_congr rfl
      intro i hi
      exact state_weight_eq r i ((interiorStates_mem r eps i).mp hi).1 beta t
    _ = _ := by
      unfold interiorStates partition
      rw [Finset.sum_sigma]

/-- Exponential suppression of the entire intermediate-denominator event
at coexistence. The named arithmetic gap budget remains a hypothesis. -/
theorem actual_coexistence_suppression (beta eps : ℝ)
    (hgap : SurvivorGapBudget) (hb : 0 < beta) (he : 0 < eps) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ r ≥ N,
      gibbs (r+1) (interiorStates (r+1) eps) beta (-freezingField beta) ≤
        Real.exp (-c*((r+1:ℕ):ℝ)) := by
  obtain ⟨eta,hη,hm⟩ := coexistence_margin beta eps hb he
  obtain ⟨N1,hN1⟩ := hgap (eta/4) (by positivity)
  obtain ⟨N2,hN2⟩ := sector_prefactor_subextensive 2 (eta/4) (by norm_num) (by positivity)
  let a := eta/16
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨N3,hN3⟩ := exists_nat_gt ((a-1-Real.log a)/(eta/8))
  refine ⟨eta/4,by positivity,max (max N1 N2) N3,?_⟩
  intro r hr
  let R : ℕ := r+1
  have hRnat : 0 < R := by dsimp [R]; omega
  have hR : 0 < (R:ℝ) := by exact_mod_cast hRnat
  have hn12 : max N1 N2 ≤ R :=
    ((le_max_left _ _).trans hr).trans (Nat.le_succ r)
  have hn1 : N1 ≤ R := (le_max_left _ _).trans hn12
  have hn2 : N2 ≤ R := (le_max_right _ _).trans hn12
  have hn3 : (N3:ℝ) ≤ (R:ℝ) := by
    exact_mod_cast ((le_max_right (max N1 N2) N3).trans hr).trans (Nat.le_succ r)
  have hB := (div_lt_iff₀ (show 0 < eta/8 by positivity)).mp (hN3.trans_le hn3)
  have hl := log_linear_budget ((2*R+1:ℕ):ℝ) a (by positivity) ha
  have hpoly : ((2*R+1:ℕ):ℝ) ≤ Real.exp (eta/4*(R:ℝ)) := by
    rw [← Real.exp_log (by positivity : 0 < ((2*R+1:ℕ):ℝ))]
    apply Real.exp_le_exp.mpr
    push_cast at hl ⊢
    dsimp [a] at hB hl
    nlinarith only [hB,hl]
  have hs : ∀ K : ℕ, partition (restrictedWords R K eps) beta (-freezingField beta) ≤
      Real.exp ((R:ℝ)*(-beta*Real.log 2-eta/2)) := by
    intro K
    by_cases hn : (restrictedWords R K eps).Nonempty
    · obtain ⟨hK,had⟩ := restricted_sector_admissible R K eps hRnat he hn
      have hK2 : (K:ℝ) ≤ 2*(R:ℝ) := by exact_mod_cast admissible_total_bound R K had
      have hg := hN1 R K hn1 hRnat hK.le hK2
      have hp := hN2 R K hn2 hRnat hK hK2
      apply (restricted_sector_from_margin R K hRnat beta eps eta he hm).trans
      calc
        _ ≤ Real.exp (eta/4*(R:ℝ)) *
            Real.exp ((R:ℝ)*(-beta*Real.log 2-eta)+eta/4*(R:ℝ)) := by
          apply mul_le_mul hp _ (Real.exp_nonneg _) (Real.exp_nonneg _)
          exact Real.exp_le_exp.mpr (by linarith only [hg])
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      unfold partition
      simp only [Finset.sum_empty]
      exact Real.exp_nonneg _
  apply actual_restricted_ground_ratio r _ beta (-freezingField beta) (eta/4)
  change jointPartition (interiorStates R eps) exponent logDenominator beta (-freezingField beta) ≤
    Real.exp (-beta*(R:ℝ)*Real.log 2-(eta/4)*(R:ℝ))
  rw [interior_partition]
  calc
    _ ≤ ∑ _K ∈ Finset.range (2*R+1), Real.exp ((R:ℝ)*(-beta*Real.log 2-eta/2)) := by
      apply Finset.sum_le_sum
      intro K _
      exact hs K
    _ = ((2*R+1:ℕ):ℝ)*Real.exp ((R:ℝ)*(-beta*Real.log 2-eta/2)) := by
      simp [nsmul_eq_mul]
    _ ≤ Real.exp (eta/4*(R:ℝ))*Real.exp ((R:ℝ)*(-beta*Real.log 2-eta/2)) :=
      mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem actual_coexistence_suppression_of_relative_gap (beta eps : ℝ)
    (hgap : SurvivorRelativeGapBound) (hb : 0 < beta) (he : 0 < eps) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ r ≥ N,
      gibbs (r+1) (interiorStates (r+1) eps) beta (-freezingField beta) ≤
        Real.exp (-c*((r+1:ℕ):ℝ)) :=
  actual_coexistence_suppression beta eps
    (gap_budget_of_log_bound (log_bound_of_relative_gap hgap)) hb he

end CollatzFormal.GeneralG90

#print axioms CollatzFormal.GeneralG90.interiorStates_mem
#print axioms CollatzFormal.GeneralG90.interior_partition
#print axioms CollatzFormal.GeneralG90.actual_coexistence_suppression
#print axioms CollatzFormal.GeneralG90.actual_coexistence_suppression_of_relative_gap
