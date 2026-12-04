import CollatzFormal.GeneralG76SurvivorRates

open scoped BigOperators
namespace CollatzFormal.GeneralG77
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG21 CollatzFormal.GeneralG25
open CollatzFormal.GeneralG29 CollatzFormal.GeneralG43 CollatzFormal.GeneralG44
open CollatzFormal.GeneralG47 CollatzFormal.GeneralG49 CollatzFormal.GeneralG59
open CollatzFormal.GeneralG63 CollatzFormal.GeneralG65 CollatzFormal.GeneralG67
open CollatzFormal.GeneralG69 CollatzFormal.GeneralG72 CollatzFormal.GeneralG73
open CollatzFormal.GeneralG74 CollatzFormal.GeneralG76

theorem admissible_slope (r K : ℕ) (hr : 0 < r) (had : (K:ℝ)*Real.log 2 ≤ (r:ℝ)*Real.log 3) :
    CollatzFormal.GeneralG43.slope r K*Real.log 2 ≤ Real.log 3 := by
  have hR : 0 < (r:ℝ) := by exact_mod_cast hr
  have hrel : (r:ℝ)*CollatzFormal.GeneralG43.slope r K=(K:ℝ) := by
    unfold CollatzFormal.GeneralG43.slope
    field_simp [hR.ne'] <;> ring
  by_contra hn
  have h := mul_lt_mul_of_pos_left (lt_of_not_ge hn) hR
  rw [← hrel] at had
  nlinarith only [h,had]

theorem survivor_cancellation_endpoint (k : ℝ) (hk : 1 < k) (had : k*Real.log 2 ≤ Real.log 3) :
    entropy k-deletionCoeff k*growthScale k=0 := by
  have hh : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 : k ≤ 2 := by
    by_contra hn
    have h := mul_lt_mul_of_pos_right (lt_of_not_ge hn) hh
    linarith only [h,had,log_three_le_two_log_two]
  have hsp : 0 ≤ Real.log k-Real.log (k-1) := sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))
  have hdiv : ((Real.log k-Real.log (k-1))/Real.log 2)*Real.log 2=Real.log k-Real.log (k-1) := by field_simp [hh.ne']
  have h1 := mul_le_mul_of_nonneg_left (le_max_right (Real.log 3) (k*Real.log 2)) (div_nonneg hsp hh.le)
  have h1' : entropy k-((Real.log k-Real.log (k-1))/Real.log 2)*growthScale k ≤ Real.log (k-1) := by
    change ((Real.log k-Real.log (k-1))/Real.log 2)*(k*Real.log 2) ≤ ((Real.log k-Real.log (k-1))/Real.log 2)*growthScale k at h1
    unfold entropy
    have h3 := congrArg (fun x : ℝ => x*k) hdiv
    nlinarith only [h1,h3]
  have hz := Real.log_nonpos (show 0 ≤ k-1 by linarith) (show k-1 ≤ 1 by linarith)
  rw [canonical_cancellation_endpoint k hk,max_eq_left (h1'.trans hz)]

theorem survivor_equal_sector_upper (r : ℕ) (beta t : ℝ) :
    sectorPartition (r+1) (r+1) beta t ≤ Real.exp (-beta*((r+1:ℕ):ℝ)*Real.log 2) := by
  have hcard : (fixedWords (r+1) (r+1)).card ≤ 1 := equal_length_total_count (r+1) 1
  unfold sectorPartition
  calc
    _ ≤ ∑ _w ∈ fixedWords (r+1) (r+1), Real.exp (-beta*((r+1:ℕ):ℝ)*Real.log 2) := by
      apply Finset.sum_le_sum
      intro w hw
      obtain ⟨hl,ht,hp⟩ := (fixedWords_mem _ _ w).mp hw
      have he := equal_length_total_all_one w hp (ht.trans hl.symm)
      rw [hl] at he
      rw [he,denominator_all_one]
      simp
    _ ≤ _ := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      have hc : ((fixedWords (r+1) (r+1)).card:ℝ) ≤ 1 := by exact_mod_cast hcard
      simpa using mul_le_mul_of_nonneg_right hc (Real.exp_nonneg (-beta*((r+1:ℕ):ℝ)*Real.log 2))

theorem admissible_positive_sector_upper (r K : ℕ) (hr : 0 < r) (hK : r < K)
    (beta t : ℝ) (ht : 0 ≤ t) (had : (K:ℝ)*Real.log 2 ≤ (r:ℝ)*Real.log 3) :
    sectorPartition r K beta t ≤ Real.exp ((r:ℝ)*fluid beta t (CollatzFormal.GeneralG43.slope r K)) := by
  let k := CollatzFormal.GeneralG43.slope r K
  have hR : 0 < (r:ℝ) := by exact_mod_cast hr
  have hk : 1 < k := by
    dsimp [k,CollatzFormal.GeneralG43.slope]
    apply (lt_div_iff₀ hR).2
    simpa using (show (r:ℝ) < (K:ℝ) by exact_mod_cast hK)
  have hrel : (K:ℝ)=(r:ℝ)*k := by dsimp [k,CollatzFormal.GeneralG43.slope]; field_simp [hR.ne'] <;> ring
  have hg : k*Real.log 2 ≤ Real.log 3 := admissible_slope r K hr had
  have hcard : ((fixedWords r K).card:ℝ) ≤ Real.exp ((r:ℝ)*entropy k) := by
    by_cases hn : 0 < (fixedWords r K).card
    · have h := unrestricted_entropy_upper _ _ _ _ hr hk hrel hn (fun w hw => (fixedWords_mem r K w).mp hw)
      rw [← Real.exp_log (by exact_mod_cast hn : 0 < ((fixedWords r K).card:ℝ))]
      exact Real.exp_le_exp.mpr h
    · have hz : (fixedWords r K).card=0 := by omega
      simp [hz,Real.exp_nonneg]
  unfold sectorPartition
  calc
    _ ≤ ∑ _w ∈ fixedWords r K, Real.exp (-beta*(K:ℝ)*Real.log 2+t*((r:ℝ)*Real.log 3)) := by
      apply Finset.sum_le_sum
      intro w hw
      obtain ⟨_,hT,_⟩ := (fixedWords_mem r K w).mp hw
      have hq : 0 < denominator w := denominator_pos w (by omega)
      have hle : denominator w ≤ fixedGap r K := by rw [← fixed_gap_eq r K w hw]; exact denominator_le_gap w
      have hl := Real.log_le_log (by exact_mod_cast hq : 0 < (denominator w:ℝ)) (by exact_mod_cast hle : (denominator w:ℝ) ≤ (fixedGap r K:ℝ))
      have hgap := fixedGap_log_max_upper r K (by omega)
      rw [max_eq_left had] at hgap
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left (hl.trans hgap) ht]
    _ = ((fixedWords r K).card:ℝ)*Real.exp (-beta*(K:ℝ)*Real.log 2+t*((r:ℝ)*Real.log 3)) := by simp [nsmul_eq_mul]
    _ ≤ Real.exp ((r:ℝ)*entropy k)*Real.exp (-beta*(K:ℝ)*Real.log 2+t*((r:ℝ)*Real.log 3)) := mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)
    _ = _ := by
      rw [← Real.exp_add]
      change Real.exp _=Real.exp ((r:ℝ)*fluid beta t k)
      unfold fluid
      rw [max_eq_left hg,hrel]
      congr 1
      ring

theorem admissible_attractive_sector_upper (r K : ℕ) (hr : 0 < r) (hK : r < K)
    (beta u : ℝ) (hb : 0 < beta) (hu : 0 ≤ u) (had : (K:ℝ)*Real.log 2 ≤ (r:ℝ)*Real.log 3) :
    sectorPartition r K beta (-u) ≤ prefactor r K*((fixedGap r K).divisors.card:ℝ)*
      Real.exp ((r:ℝ)*survivorLimit beta (-u)+u*gapLoss r K) := by
  let k := CollatzFormal.GeneralG43.slope r K
  let c := deletionCoeff k
  let D := Real.log (fixedGap r K:ℝ)
  let L := gapLoss r K
  let P := survivorLimit beta (-u)
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hk : 1 < k := by
    dsimp [k,CollatzFormal.GeneralG43.slope]
    apply (lt_div_iff₀ hr').2
    simpa using (show (r:ℝ) < (K:ℝ) by exact_mod_cast hK)
  have hrel : (K:ℝ)=(r:ℝ)*k := by dsimp [k,CollatzFormal.GeneralG43.slope]; field_simp [hr'.ne'] <;> ring
  have hL : 0 ≤ L := gapLoss_nonnegative r K (by omega)
  have hD : 0 ≤ D := Real.log_nonneg (by exact_mod_cast (show 1 ≤ fixedGap r K by have h := fixed_gap_pos r K (by omega); omega))
  have he : D=(r:ℝ)*growthScale k-L := by
    dsimp [D,L,gapLoss,k]
    rw [slope_scale r K hr]
    ring
  have hC : 0 ≤ c := (deletionCoeff_bounds k hk).1
  have hA : 0 ≤ prefactor r K*((fixedGap r K).divisors.card:ℝ) := by unfold prefactor; positivity
  have hg := admissible_slope r K hr had
  have hf := survivor_fluid_le_limit beta (-u) k hb hk hg
  have hbase : entropy k-c*growthScale k-beta*k*Real.log 2 ≤ P := by
    have h := survivor_cancellation_endpoint k hk hg
    have hcost : -beta*k*Real.log 2 ≤ -beta*Real.log 2 := by
      nlinarith only [mul_nonneg (show 0 ≤ k-1 by linarith) (mul_nonneg hb.le (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)))]
    change entropy k-deletionCoeff k*growthScale k-beta*k*Real.log 2 ≤ survivorLimit beta (-u)
    linarith only [h,hcost,survivor_ground_le_limit beta (-u)]
  have hs := actual_sector_envelope r K hr hK beta u
  change sectorPartition r K beta (-u) ≤ Real.exp (-beta*(K:ℝ)*Real.log 2-u*D)*
    (prefactor r K*Real.exp ((r:ℝ)*entropy k)*(((fixedGap r K).divisors.card:ℝ)*Real.exp (max 0 ((u-c)*D)))) at hs
  have hExp : -beta*(K:ℝ)*Real.log 2-u*D+(r:ℝ)*entropy k+max 0 ((u-c)*D) ≤ (r:ℝ)*P+u*L := by
    by_cases huc : u ≤ c
    · rw [max_eq_left (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr huc) hD),he,hrel]
      have hF := mul_le_mul_of_nonneg_left hf hr'.le
      change (r:ℝ)*(entropy k-beta*k*Real.log 2+(-u)*growthScale k) ≤ (r:ℝ)*P at hF
      nlinarith only [hF]
    · have hcu : c ≤ u := le_of_lt (lt_of_not_ge huc)
      rw [max_eq_right (mul_nonneg (sub_nonneg.mpr hcu) hD),he,hrel]
      have hG := mul_le_mul_of_nonneg_left hbase hr'.le
      nlinarith only [hG,mul_le_mul_of_nonneg_right hcu hL]
  apply hs.trans
  calc
    _ = prefactor r K*((fixedGap r K).divisors.card:ℝ)*Real.exp (-beta*(K:ℝ)*Real.log 2-u*D+(r:ℝ)*entropy k+max 0 ((u-c)*D)) := by rw [Real.exp_add,Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) hA

theorem survivor_sector_upper_eventual (hgap : LogarithmicGapInput) (beta t eps : ℝ)
    (hb : 0 < beta) (he : 0 < eps) :
    ∃ N : ℕ, ∀ r K : ℕ, N ≤ r →
      survivorSector (r+1) K beta t ≤ Real.exp (((r+1:ℕ):ℝ)*(survivorLimit beta t+eps)) := by
  let a := eps/(2*(|t|+1))
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨N1,hN1⟩ := gapLoss_subextensive hgap 2 a (by norm_num) ha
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

theorem survivor_upper_from_sectors (beta t eps : ℝ) (he : 0 < eps)
    (hs : ∃ N : ℕ, ∀ r K : ℕ, N ≤ r →
      survivorSector (r+1) K beta t ≤ Real.exp (((r+1:ℕ):ℝ)*(survivorLimit beta t+eps/2))) :
    ∃ N : ℕ, ∀ r ≥ N, survivorPressure (r+1) beta t ≤ survivorLimit beta t+eps := by
  obtain ⟨N1,hN1⟩ := hs
  let a := eps/8
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨N2,hN2⟩ := exists_nat_gt ((a-1-Real.log a)/(eps/4))
  refine ⟨max N1 N2,?_⟩
  intro r hr
  let R : ℕ := r+1
  have hR : 0 < (R:ℝ) := by dsimp [R]; positivity
  have hN : (N2:ℝ) ≤ (R:ℝ) := by exact_mod_cast ((le_max_right N1 N2).trans hr).trans (Nat.le_succ r)
  have hB := (div_lt_iff₀ (show 0 < eps/4 by positivity)).mp (hN2.trans_le hN)
  have hl := log_linear_budget ((2*R+1:ℕ):ℝ) a (by positivity) ha
  have hpoly : ((2*R+1:ℕ):ℝ) ≤ Real.exp (eps/2*(R:ℝ)) := by
    rw [← Real.exp_log (by positivity : 0 < ((2*R+1:ℕ):ℝ))]
    apply Real.exp_le_exp.mpr
    push_cast at hl ⊢
    dsimp [a] at hB hl
    nlinarith only [hB,hl]
  have hp : survivorPartition R beta t ≤ Real.exp ((R:ℝ)*(survivorLimit beta t+eps)) := by
    unfold survivorPartition
    calc
      _ ≤ ∑ _K ∈ Finset.range (2*R+1), Real.exp ((R:ℝ)*(survivorLimit beta t+eps/2)) := by
        apply Finset.sum_le_sum
        intro K _
        exact hN1 r K ((le_max_left _ _).trans hr)
      _ = ((2*R+1:ℕ):ℝ)*Real.exp ((R:ℝ)*(survivorLimit beta t+eps/2)) := by simp [nsmul_eq_mul]
      _ ≤ Real.exp (eps/2*(R:ℝ))*Real.exp ((R:ℝ)*(survivorLimit beta t+eps/2)) := mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hpos : 0 < survivorPartition R beta t := (Real.exp_pos _).trans_le (survivor_ground_lower r beta t)
  have h := Real.log_le_log hpos hp
  rw [Real.log_exp] at h
  rw [mul_comm (R:ℝ) (survivorLimit beta t+eps)] at h
  exact (div_le_iff₀ hR).2 h


theorem survivor_upper_eventual (hgap : LogarithmicGapInput) (beta t eps : ℝ) (hb : 0 < beta) (he : 0 < eps) :
    ∃ N : ℕ, ∀ r ≥ N, survivorPressure (r+1) beta t ≤ survivorLimit beta t+eps := by
  exact survivor_upper_from_sectors beta t eps he (survivor_sector_upper_eventual hgap beta t (eps/2) hb (by positivity))

/-- Nonnegative source does not require a logarithmic separation hypothesis. -/
theorem survivor_positive_upper_eventual (beta t eps : ℝ) (hb : 0 < beta) (ht : 0 ≤ t) (he : 0 < eps) :
    ∃ N : ℕ, ∀ r ≥ N, survivorPressure (r+1) beta t ≤ survivorLimit beta t+eps := by
  apply survivor_upper_from_sectors beta t eps he
  refine ⟨0,?_⟩
  intro r K _
  let R : ℕ := r+1
  have hR : 0 < (R:ℝ) := by dsimp [R]; positivity
  by_cases had : (K:ℝ)*Real.log 2 ≤ (R:ℝ)*Real.log 3
  · apply (survivorSector_le_sector R K beta t).trans
    by_cases hbelow : K < R
    · rw [sector_below_length_zero R K hbelow]
      exact Real.exp_nonneg _
    · by_cases hEq : K=R
      · rw [hEq]
        apply (survivor_equal_sector_upper r beta t).trans
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_left (survivor_ground_le_limit beta t) hR.le
        nlinarith only [h,mul_nonneg he.le hR.le]
      · have hlt : R < K := by omega
        apply (admissible_positive_sector_upper R K (by dsimp [R]; omega) hlt beta t ht had).trans
        apply Real.exp_le_exp.mpr
        have hk : 1 < CollatzFormal.GeneralG43.slope R K := by
          unfold CollatzFormal.GeneralG43.slope
          apply (lt_div_iff₀ hR).2
          simpa using (show (R:ℝ) < (K:ℝ) by exact_mod_cast hlt)
        have h := mul_le_mul_of_nonneg_left (survivor_fluid_le_limit beta t _ hb hk (admissible_slope R K (by dsimp [R]; omega) had)) hR.le
        nlinarith only [h,mul_nonneg he.le hR.le]
  · rw [survivorSector_zero_of_inadmissible R K beta t had]
    exact Real.exp_nonneg _

end CollatzFormal.GeneralG77

#print axioms CollatzFormal.GeneralG77.admissible_slope
#print axioms CollatzFormal.GeneralG77.survivor_cancellation_endpoint
#print axioms CollatzFormal.GeneralG77.survivor_equal_sector_upper
#print axioms CollatzFormal.GeneralG77.admissible_positive_sector_upper
#print axioms CollatzFormal.GeneralG77.admissible_attractive_sector_upper
#print axioms CollatzFormal.GeneralG77.survivor_sector_upper_eventual
#print axioms CollatzFormal.GeneralG77.survivor_upper_from_sectors
#print axioms CollatzFormal.GeneralG77.survivor_upper_eventual
#print axioms CollatzFormal.GeneralG77.survivor_positive_upper_eventual
