import CollatzFormal.GeneralG79SurvivorPressureLimit

open scoped BigOperators
namespace CollatzFormal.GeneralG80
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG21 CollatzFormal.GeneralG25
open CollatzFormal.GeneralG29 CollatzFormal.GeneralG43 CollatzFormal.GeneralG44
open CollatzFormal.GeneralG47 CollatzFormal.GeneralG49 CollatzFormal.GeneralG54
open CollatzFormal.GeneralG57 CollatzFormal.GeneralG59 CollatzFormal.GeneralG63
open CollatzFormal.GeneralG65 CollatzFormal.GeneralG66 CollatzFormal.GeneralG67
open CollatzFormal.GeneralG69 CollatzFormal.GeneralG72 CollatzFormal.GeneralG73
open CollatzFormal.GeneralG74 CollatzFormal.GeneralG76 CollatzFormal.GeneralG77
open CollatzFormal.GeneralG78 CollatzFormal.GeneralG79

/-- The restricted uniform gap budget actually needed by survivor sectors. -/
def SurvivorGapBudget : Prop :=
  ∀ eps : ℝ, 0 < eps → ∃ N : ℕ, ∀ r K : ℕ, N ≤ r → 0 < r →
    r ≤ K → (K:ℝ) ≤ 2*(r:ℝ) → gapLoss r K ≤ eps*(r:ℝ)

/-- A logarithmic bound on gap loss in the survivor window. Matveev supplies
this classically; it is an explicit hypothesis, not an additional axiom. -/
def SurvivorLogGapBound : Prop :=
  ∃ A B : ℝ, 0 ≤ B ∧ ∀ r K : ℕ, 0 < r → r ≤ K →
    (K:ℝ) ≤ 2*(r:ℝ) → gapLoss r K ≤ A+B*Real.log ((r:ℝ)+1)

/-- Multiplicative form of the classical lower bound on the relative gap. -/
def SurvivorRelativeGapBound : Prop :=
  ∃ A B : ℝ, 0 ≤ B ∧ ∀ r K : ℕ, 0 < r → r ≤ K →
    (K:ℝ) ≤ 2*(r:ℝ) →
    Real.exp (-A-B*Real.log ((r:ℝ)+1)) ≤
      (fixedGap r K:ℝ)/Real.exp (max ((r:ℝ)*Real.log 3) ((K:ℝ)*Real.log 2))

theorem log_bound_of_relative_gap (h : SurvivorRelativeGapBound) : SurvivorLogGapBound := by
  obtain ⟨A,B,hB,hbound⟩ := h
  refine ⟨A,B,hB,?_⟩
  intro r K hr hK hK2
  have hpos : 0 < (fixedGap r K:ℝ) := by exact_mod_cast fixed_gap_pos r K (by omega)
  have hl := Real.log_le_log (Real.exp_pos _) (hbound r K hr hK hK2)
  rw [Real.log_exp,Real.log_div hpos.ne' (Real.exp_pos _).ne',Real.log_exp] at hl
  unfold gapLoss
  linarith only [hl]

theorem gap_budget_of_existing_input (h : LogarithmicGapInput) : SurvivorGapBudget := by
  intro eps he
  exact gapLoss_subextensive h 2 eps (by norm_num) he

theorem gap_budget_of_log_bound (h : SurvivorLogGapBound) : SurvivorGapBudget := by
  obtain ⟨A,B,hB,hbound⟩ := h
  intro eps he
  let a := eps/(2*(B+1))
  have ha : 0 < a := by dsimp [a]; positivity
  have hba : B*a ≤ eps/2 := by
    have hh : (B+1)*a=eps/2 := by dsimp [a]; field_simp [show B+1 ≠ 0 by linarith] <;> ring
    linarith only [hh,ha]
  let C := A+B*(2*a-1-Real.log a)
  obtain ⟨N,hN⟩ := exists_nat_gt (C/(eps/2))
  refine ⟨N,?_⟩
  intro r K hr hrpos hK hK2
  have hR : 0 ≤ (r:ℝ) := by positivity
  have hNr : (N:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hC : C < eps/2*(r:ℝ) := by
    have hh := (div_lt_iff₀ (show 0 < eps/2 by positivity)).mp (hN.trans_le hNr)
    linarith only [hh]
  have hl := log_linear_budget ((r:ℝ)+1) a (by positivity) ha
  have hm := mul_le_mul_of_nonneg_left hl hB
  have ht := mul_le_mul_of_nonneg_right hba hR
  have hg := hbound r K hrpos hK hK2
  dsimp [C] at hC
  nlinarith only [hm,ht,hC,hg,mul_nonneg hB ha.le]

theorem survivor_sector_upper_from_budget (hgap : SurvivorGapBudget) (beta t eps : ℝ)
    (hb : 0 < beta) (he : 0 < eps) :
    ∃ N : ℕ, ∀ r K : ℕ, N ≤ r →
      survivorSector (r+1) K beta t ≤ Real.exp (((r+1:ℕ):ℝ)*(survivorLimit beta t+eps)) := by
  let a := eps/(2*(|t|+1))
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨N1,hN1⟩ := hgap a ha
  obtain ⟨N2,hN2⟩ := sector_prefactor_subextensive 2 (eps/2) (by norm_num) (by positivity)
  refine ⟨max N1 N2,?_⟩
  intro r K hr
  let R : ℕ := r+1
  have hR : 0 < (R:ℝ) := by dsimp [R]; positivity
  by_cases had : (K:ℝ)*Real.log 2 ≤ (R:ℝ)*Real.log 3
  · apply (survivorSector_le_sector R K beta t).trans
    by_cases hbelow : K < R
    · rw [sector_below_length_zero R K hbelow]
      exact Real.exp_nonneg _
    · by_cases heq : K=R
      · rw [heq]
        apply (survivor_equal_sector_upper r beta t).trans
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_left (survivor_ground_le_limit beta t) hR.le
        nlinarith only [h,mul_nonneg he.le hR.le]
      · have hlt : R < K := by omega
        by_cases ht : 0 ≤ t
        · apply (admissible_positive_sector_upper R K (by dsimp [R]; omega) hlt beta t ht had).trans
          apply Real.exp_le_exp.mpr
          have hk : 1 < CollatzFormal.GeneralG43.slope R K := by
            unfold CollatzFormal.GeneralG43.slope
            apply (lt_div_iff₀ hR).2
            simpa using (show (R:ℝ) < (K:ℝ) by exact_mod_cast hlt)
          have h := mul_le_mul_of_nonneg_left (survivor_fluid_le_limit beta t _ hb hk (admissible_slope R K (by dsimp [R]; omega) had)) hR.le
          nlinarith only [h,mul_nonneg he.le hR.le]
        · let u := -t
          have hu : 0 ≤ u := by dsimp [u]; linarith
          have ht' : -u=t := by dsimp [u]; ring
          have hK : (K:ℝ) ≤ 2*(R:ℝ) := by exact_mod_cast admissible_total_bound R K had
          have hN1' : N1 ≤ R := ((le_max_left _ _).trans hr).trans (Nat.le_succ r)
          have hN2' : N2 ≤ R := ((le_max_right _ _).trans hr).trans (Nat.le_succ r)
          have hg := hN1 R K hN1' (by dsimp [R]; omega) hlt.le hK
          have hp := hN2 R K hN2' (by dsimp [R]; omega) hlt hK
          have hau : u*a ≤ eps/2 := by
            have heq' : (u+1)*a=eps/2 := by
              dsimp [a,u]
              rw [abs_of_neg (lt_of_not_ge ht)]
              field_simp [show -t+1 ≠ 0 by linarith]
            linarith only [heq',ha]
          rw [← ht']
          apply (admissible_attractive_sector_upper R K (by dsimp [R]; omega) hlt beta u hb hu had).trans
          calc
            _ ≤ Real.exp (eps/2*(R:ℝ))*Real.exp ((R:ℝ)*survivorLimit beta (-u)+eps/2*(R:ℝ)) := by
              apply mul_le_mul hp _ (Real.exp_nonneg _) (Real.exp_nonneg _)
              apply Real.exp_le_exp.mpr
              have h1 := mul_le_mul_of_nonneg_left hg hu
              have h2 := mul_le_mul_of_nonneg_right hau hR.le
              nlinarith only [h1,h2]
            _ = _ := by rw [← Real.exp_add]; congr 1; ring
  · rw [survivorSector_zero_of_inadmissible R K beta t had]
    exact Real.exp_nonneg _

theorem survivor_pressure_limit_of_budget (hgap : SurvivorGapBudget) (beta t : ℝ)
    (hb : 0 < beta) (htb : t < beta) :
    Filter.Tendsto (fun r : ℕ => survivorPressure (r+1) beta t) Filter.atTop (nhds (survivorLimit beta t)) := by
  apply Metric.tendsto_atTop.2
  intro eps he
  obtain ⟨N1,hN1⟩ := survivor_lower_eventual beta t (eps/2) hb htb (by positivity)
  obtain ⟨N2,hN2⟩ := survivor_upper_from_sectors beta t (eps/2) (by positivity)
    (survivor_sector_upper_from_budget hgap beta t (eps/2/2) hb (by positivity))
  refine ⟨max N1 N2,?_⟩
  intro r hr
  have hlo := hN1 r ((le_max_left _ _).trans hr)
  have hhi := hN2 r ((le_max_right _ _).trans hr)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [hlo,hhi,he]

theorem survivor_pressure_limit_of_log_bound (h : SurvivorLogGapBound) (beta t : ℝ)
    (hb : 0 < beta) (htb : t < beta) :
    Filter.Tendsto (fun r : ℕ => survivorPressure (r+1) beta t) Filter.atTop (nhds (survivorLimit beta t)) :=
  survivor_pressure_limit_of_budget (gap_budget_of_log_bound h) beta t hb htb

theorem survivor_pressure_limit_of_relative_gap (h : SurvivorRelativeGapBound) (beta t : ℝ)
    (hb : 0 < beta) (htb : t < beta) :
    Filter.Tendsto (fun r : ℕ => survivorPressure (r+1) beta t) Filter.atTop (nhds (survivorLimit beta t)) :=
  survivor_pressure_limit_of_log_bound (log_bound_of_relative_gap h) beta t hb htb

end CollatzFormal.GeneralG80

#print axioms CollatzFormal.GeneralG80.gap_budget_of_existing_input
#print axioms CollatzFormal.GeneralG80.gap_budget_of_log_bound
#print axioms CollatzFormal.GeneralG80.survivor_sector_upper_from_budget
#print axioms CollatzFormal.GeneralG80.survivor_pressure_limit_of_budget
#print axioms CollatzFormal.GeneralG80.survivor_pressure_limit_of_log_bound

#print axioms CollatzFormal.GeneralG80.log_bound_of_relative_gap
#print axioms CollatzFormal.GeneralG80.survivor_pressure_limit_of_relative_gap
