import CollatzFormal.GeneralG72AttractiveUniformUpper

open scoped BigOperators
namespace CollatzFormal.GeneralG73
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG21 CollatzFormal.GeneralG24
open CollatzFormal.GeneralG31 CollatzFormal.GeneralG44 CollatzFormal.GeneralG47
open CollatzFormal.GeneralG59 CollatzFormal.GeneralG60 CollatzFormal.GeneralG62
open CollatzFormal.GeneralG64 CollatzFormal.GeneralG67 CollatzFormal.GeneralG70
open CollatzFormal.GeneralG71 CollatzFormal.GeneralG72

/-- Exhaust a finite box by its actual fixed-total sectors and the actual tail. -/
theorem box_sector_tail_upper (M r L : ℕ) (hr : 0 < r) (beta t : ℝ) :
    actualBox M r beta t ≤ (∑ K ∈ Finset.range (L+1), sectorPartition r K beta t)+weightedBoxTail M r L beta t := by
  classical
  unfold actualBox partition weightedBoxTail
  calc
    _ ≤ ∑ w ∈ wordBox M r, ((∑ K ∈ Finset.range (L+1), if valuationTotal w=K then weight beta t w else 0)+
        (if L ≤ valuationTotal w then weight beta t w else 0)) := by
      apply Finset.sum_le_sum
      intro w hw
      by_cases h : valuationTotal w ≤ L
      · have hm : valuationTotal w ∈ Finset.range (L+1) := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single (valuationTotal w)]
        · rw [if_pos rfl]
          exact le_add_of_nonneg_right (by split <;> simp [weight,Real.exp_nonneg])
        · intro b hb hne
          simp [Ne.symm hne]
        · intro hn
          exact False.elim (hn hm)
      · have hL : L ≤ valuationTotal w := by omega
        rw [if_pos hL]
        exact le_add_of_nonneg_left (Finset.sum_nonneg (fun K _ => by split <;> simp [weight,Real.exp_nonneg]))
    _ = (∑ K ∈ Finset.range (L+1), ∑ w ∈ wordBox M r, if valuationTotal w=K then weight beta t w else 0)+
        weightedBoxTail M r L beta t := by
      have hsum : (∑ w ∈ wordBox M r, ∑ K ∈ Finset.range (L+1), if valuationTotal w=K then weight beta t w else 0) =
          ∑ K ∈ Finset.range (L+1), ∑ w ∈ wordBox M r, if valuationTotal w=K then weight beta t w else 0 := by
        rw [Finset.sum_comm]
      have htail : (∑ w ∈ wordBox M r, if L ≤ valuationTotal w then weight beta t w else 0)=weightedBoxTail M r L beta t := by
        rw [← Finset.sum_filter]
        rfl
      rw [Finset.sum_add_distrib,hsum,htail]
    _ ≤ _ := by
      apply add_le_add _ (le_refl _)
      apply Finset.sum_le_sum
      intro K hK
      rw [← Finset.sum_filter]
      unfold sectorPartition
      have hsub : (wordBox M r).filter (fun w => valuationTotal w=K) ⊆ fixedWords r K := by
        intro w hw
        obtain ⟨hw',ht⟩ := Finset.mem_filter.mp hw
        obtain ⟨hl,hp⟩ := (wordBox_mem M r w).mp hw'
        exact (fixedWords_mem r K w).mpr ⟨hl,ht,fun a ha => (hp a ha).1⟩
      calc
        _ = ∑ w ∈ (wordBox M r).filter (fun w => valuationTotal w=K), Real.exp (-beta*(K:ℝ)*Real.log 2+t*Real.log (CollatzFormal.GeneralG29.denominator w:ℝ)) := by
          apply Finset.sum_congr rfl
          intro w hw
          unfold weight
          rw [(Finset.mem_filter.mp hw).2]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => Real.exp_nonneg _)

theorem sector_below_length_zero (r K : ℕ) (hK : K < r) (beta t : ℝ) : sectorPartition r K beta t=0 := by
  have he : fixedWords r K=∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨w,hw⟩
    obtain ⟨hl,ht,hp⟩ := (fixedWords_mem r K w).mp hw
    have h := positive_total_ge_length w hp
    omega
  simp [sectorPartition,he]

theorem attractive_upper_eventual (hgap : LogarithmicGapInput) (beta u eps : ℝ)
    (hb : 0 < beta) (hu : 0 ≤ u) (he : 0 < eps) :
    ∃ N : ℕ, ∀ r ≥ N, fullPressure (r+1) beta (-u) ≤ attractivePressure beta u+eps := by
  let P := attractivePressure beta u
  let b := beta/2*Real.log 2
  have hb' : 0 < b := by dsimp [b]; positivity
  obtain ⟨A,hA⟩ := exists_nat_gt (max 1 ((Real.log (geom (beta/2))-P)/b))
  have hA1 : 1 ≤ (A:ℝ) := (le_max_left _ _).trans hA.le
  have hA' := (div_lt_iff₀ hb').mp ((le_max_right _ _).trans_lt hA)
  obtain ⟨N1,hN1⟩ := attractive_bounded_slope_eventual hgap (A:ℝ) beta u (eps/2) hA1 hb hu (by positivity)
  let a := eps/4
  have ha : 0 < a := by dsimp [a]; positivity
  let B := Real.log ((A:ℝ)+2)-1-Real.log a
  obtain ⟨N2,hN2⟩ := exists_nat_gt (B/a)
  refine ⟨max N1 N2,?_⟩
  intro r hr
  let R : ℕ := r+1
  let L : ℕ := A*R
  have hR : 0 < (R:ℝ) := by dsimp [R]; positivity
  have hR1 : 1 ≤ (R:ℝ) := by
    exact_mod_cast (show 1 ≤ R by dsimp [R]; omega)
  have hN : (N2:ℝ) ≤ (R:ℝ) := by dsimp [R]; exact_mod_cast ((le_max_right N1 N2).trans hr).trans (Nat.le_succ r)
  have hB := (div_lt_iff₀ ha).mp (hN2.trans_le hN)
  have hlog := log_linear_budget (R:ℝ) a hR ha
  have hLL : ((L:ℝ)+2) ≤ ((A:ℝ)+2)*(R:ℝ) := by
    dsimp [L]
    push_cast
    nlinarith only [hR1]
  have hlogL := Real.log_le_log (by positivity : 0 < (L:ℝ)+2) hLL
  rw [Real.log_mul (by positivity : (A:ℝ)+2 ≠ 0) hR.ne'] at hlogL
  have hpoly : (L:ℝ)+2 ≤ Real.exp (eps/2*(R:ℝ)) := by
    rw [← Real.exp_log (by positivity : 0 < (L:ℝ)+2)]
    apply Real.exp_le_exp.mpr
    dsimp [B,a] at hB hlog
    nlinarith only [hlogL,hB,hlog]
  have hsec : ∀ K ∈ Finset.range (L+1), sectorPartition R K beta (-u) ≤ Real.exp ((R:ℝ)*(P+eps/2)) := by
    intro K hK
    by_cases hh : K < R
    · rw [sector_below_length_zero R K hh]
      exact Real.exp_nonneg _
    · have hk : (K:ℝ) ≤ (A:ℝ)*(R:ℝ) := by
        have h : K ≤ L := by have h := Finset.mem_range.mp hK; omega
        dsimp [L] at h
        exact_mod_cast h
      have hKR : R ≤ K := le_of_not_gt hh
      exact hN1 r K ((le_max_left _ _).trans hr) (by dsimp [R] at hKR; omega) hk hKR
  have htail : ∀ M : ℕ, weightedBoxTail M R L beta (-u) ≤ Real.exp ((R:ℝ)*P) := by
    intro M
    have hd : 0 < beta-max (-u) 0 := by rw [max_eq_right (by linarith)]; simpa using hb
    have h := actual_weighted_box_tail M R L (by dsimp [R]; omega) beta (-u) hd
    rw [max_eq_right (show -u ≤ 0 by linarith)] at h
    simp only [sub_zero,zero_mul,zero_sub] at h
    have hneg : -beta / 2 = -(beta / 2) := by ring
    rw [hneg] at h
    change weightedBoxTail M R L beta (-u) ≤ Real.exp (-(beta/2*(L:ℝ)*Real.log 2))*(geom (beta/2))^R at h
    apply h.trans
    have hg := geom_pos (beta/2) (by positivity)
    have heq : (geom (beta/2))^R=Real.exp ((R:ℝ)*Real.log (geom (beta/2))) := by
      rw [mul_comm (R:ℝ),exp_nat_weight,Real.exp_log hg]
    rw [heq,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hL : (L:ℝ)=(A:ℝ)*(R:ℝ) := by simp [L]
    rw [hL]
    dsimp [b] at hA'
    nlinarith only [mul_le_mul_of_nonneg_right hA'.le hR.le]
  have hfull : fullPartition R beta (-u) ≤ Real.exp ((R:ℝ)*(P+eps)) := by
    apply full_le_of_box_le
    intro M
    have h := box_sector_tail_upper M R L (by dsimp [R]; omega) beta (-u)
    apply h.trans
    calc
      _ ≤ (((L:ℝ)+1)*Real.exp ((R:ℝ)*(P+eps/2)))+Real.exp ((R:ℝ)*P) := by
        apply add_le_add _ (htail M)
        have hs := Finset.sum_le_sum hsec
        simpa [nsmul_eq_mul] using hs
      _ ≤ ((L:ℝ)+2)*Real.exp ((R:ℝ)*(P+eps/2)) := by
        have he' : Real.exp ((R:ℝ)*P) ≤ Real.exp ((R:ℝ)*(P+eps/2)) := Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg he.le hR.le])
        linarith only [he']
      _ ≤ Real.exp (eps/2*(R:ℝ))*Real.exp ((R:ℝ)*(P+eps/2)) := mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hpos : 0 < fullPartition R beta (-u) := by
    have hd : 0 < beta-max (-u) 0 := by rw [max_eq_right (by linarith)]; simpa using hb
    exact (Real.exp_pos _).trans_le (full_ground_lower r beta (-u) hd)
  have hf := Real.log_le_log hpos hfull
  rw [Real.log_exp] at hf
  change Real.log (fullPartition R beta (-u))/(R:ℝ) ≤ P+eps
  apply (div_le_iff₀ hR).2
  rw [mul_comm (P+eps) (R:ℝ)]
  exact hf

/-- Actual attractive pressure limit, conditional only on the explicitly
stated classical logarithmic gap theorem. No new Lean axiom is declared. -/
theorem full_attractive_pressure_limit (hgap : LogarithmicGapInput) (beta u : ℝ)
    (hb : 0 < beta) (hu : 0 ≤ u) :
    Filter.Tendsto (fun r : ℕ => fullPressure (r+1) beta (-u)) Filter.atTop (nhds (attractivePressure beta u)) := by
  apply Metric.tendsto_atTop.2
  intro eps he
  obtain ⟨N1,hN1⟩ := attractive_lower_eventual beta u (eps/2) hb hu (by positivity)
  obtain ⟨N2,hN2⟩ := attractive_upper_eventual hgap beta u (eps/2) hb hu (by positivity)
  refine ⟨max N1 N2,?_⟩
  intro r hr
  have hlo := hN1 r ((le_max_left _ _).trans hr)
  have hhi := hN2 r ((le_max_right _ _).trans hr)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [hlo,hhi,he]

end CollatzFormal.GeneralG73

#print axioms CollatzFormal.GeneralG73.box_sector_tail_upper
#print axioms CollatzFormal.GeneralG73.sector_below_length_zero
#print axioms CollatzFormal.GeneralG73.attractive_upper_eventual
#print axioms CollatzFormal.GeneralG73.full_attractive_pressure_limit
