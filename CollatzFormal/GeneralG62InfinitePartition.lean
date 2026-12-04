import CollatzFormal.GeneralG61ActualFluidLower
import CollatzFormal.GeneralG31PartitionBounds

open scoped BigOperators
namespace CollatzFormal.GeneralG62
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG24 CollatzFormal.GeneralG31
open CollatzFormal.GeneralG44 CollatzFormal.GeneralG47 CollatzFormal.GeneralG60

noncomputable def actualBox (M r : ℕ) (beta t : ℝ) : ℝ :=
  partition (wordBox M r) beta t

/-- Unrestricted positive series, defined by the supremum of its finite boxes. -/
noncomputable def fullPartition (r : ℕ) (beta t : ℝ) : ℝ :=
  sSup (Set.range (fun M : ℕ => actualBox M r beta t))

noncomputable def fullPressure (r : ℕ) (beta t : ℝ) : ℝ :=
  Real.log (fullPartition r beta t)/(r:ℝ)

theorem actualBox_mono (r : ℕ) (beta t : ℝ) : Monotone (fun M => actualBox M r beta t) := by
  intro M N hMN
  apply partition_mono
  intro w hw
  obtain ⟨hl,hp⟩ := (wordBox_mem M r w).mp hw
  exact (wordBox_mem N r w).mpr ⟨hl,fun a ha => ⟨(hp a ha).1,(hp a ha).2.trans hMN⟩⟩

theorem actualBox_bounded (r : ℕ) (hr : 0 < r) (beta t : ℝ) (hd : 0 < beta-max t 0) :
    BddAbove (Set.range (fun M : ℕ => actualBox M r beta t)) := by
  refine ⟨Real.exp (max t 0*(Real.log 2+(r:ℝ)*Real.log 3)) *
    (Real.exp (-(beta-max t 0)/2*Real.log 2)/(1-Real.exp (-(beta-max t 0)/2*Real.log 2)))^r, ?_⟩
  rintro x ⟨M,rfl⟩
  simpa [actualBox,partition,weight,weightedBoxTail] using actual_weighted_box_tail M r 0 hr beta t hd

theorem actualBox_le_full (M r : ℕ) (hr : 0 < r) (beta t : ℝ) (hd : 0 < beta-max t 0) :
    actualBox M r beta t ≤ fullPartition r beta t := by
  exact le_csSup (actualBox_bounded r hr beta t hd) ⟨M,rfl⟩

theorem full_le_of_box_le (r : ℕ) (beta t U : ℝ) (h : ∀ M, actualBox M r beta t ≤ U) :
    fullPartition r beta t ≤ U := by
  apply csSup_le (Set.range_nonempty _)
  rintro x ⟨M,rfl⟩
  exact h M

theorem finite_subset_le_full (W : Finset (List ℕ)) (r : ℕ) (hr : 0 < r) (beta t : ℝ)
    (hd : 0 < beta-max t 0) (hw : ∀ w ∈ W, w.length=r ∧ ∀ a ∈ w, 0 < a) :
    partition W beta t ≤ fullPartition r beta t := by
  let M := ∑ w ∈ W, valuationTotal w
  have hsub : W ⊆ wordBox M r := by
    intro w hm
    obtain ⟨hl,hp⟩ := hw w hm
    apply (wordBox_mem M r w).mpr
    refine ⟨hl,fun a ha => ⟨hp a ha,?_⟩⟩
    exact (CollatzFormal.GeneralG21.valuation_le_total w a ha).trans
      (Finset.single_le_sum (f := valuationTotal) (fun v _ => Nat.zero_le _) hm)
  exact (partition_mono W _ beta t hsub).trans (actualBox_le_full M r hr beta t hd)

theorem sector_le_full (r K : ℕ) (hr : 0 < r) (beta t : ℝ) (hd : 0 < beta-max t 0) :
    sectorPartition r K beta t ≤ fullPartition r beta t := by
  have he : sectorPartition r K beta t = partition (fixedWords r K) beta t := by
    unfold sectorPartition partition
    apply Finset.sum_congr rfl
    intro w hw
    unfold weight
    rw [((fixedWords_mem r K w).mp hw).2.1]
  rw [he]
  exact finite_subset_le_full _ r hr beta t hd (fun w hw => ⟨((fixedWords_mem r K w).mp hw).1,((fixedWords_mem r K w).mp hw).2.2⟩)

theorem full_ground_lower (r : ℕ) (beta t : ℝ) (hd : 0 < beta-max t 0) :
    Real.exp (-beta*((r+1:ℕ):ℝ)*Real.log 2) ≤ fullPartition (r+1) beta t := by
  have hw : List.replicate (r+1) 1 ∈ wordBox 1 (r+1) := by
    apply (wordBox_mem 1 (r+1) _).mpr
    refine ⟨by simp,?_⟩
    intro a ha
    have he : a=1 := by simpa using ha
    subst a
    omega
  exact (ground_lower_unconditional _ r beta t hw).trans (actualBox_le_full 1 (r+1) (by omega) beta t hd)

theorem actualBox_tendsto_full (r : ℕ) (hr : 0 < r) (beta t : ℝ) (hd : 0 < beta-max t 0) :
    Filter.Tendsto (fun M : ℕ => actualBox M r beta t) Filter.atTop (nhds (fullPartition r beta t)) := by
  apply Metric.tendsto_atTop.2
  intro eps he
  have hex : ∃ M : ℕ, fullPartition r beta t-eps < actualBox M r beta t := by
    by_contra h
    push_neg at h
    have hu := full_le_of_box_le r beta t _ h
    linarith
  obtain ⟨M,hM⟩ := hex
  refine ⟨M,?_⟩
  intro n hn
  have hlo := (actualBox_mono r beta t hn)
  have hhi := actualBox_le_full n r hr beta t hd
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

end CollatzFormal.GeneralG62

#print axioms CollatzFormal.GeneralG62.actualBox_mono
#print axioms CollatzFormal.GeneralG62.actualBox_bounded
#print axioms CollatzFormal.GeneralG62.actualBox_le_full
#print axioms CollatzFormal.GeneralG62.full_le_of_box_le
#print axioms CollatzFormal.GeneralG62.finite_subset_le_full
#print axioms CollatzFormal.GeneralG62.sector_le_full
#print axioms CollatzFormal.GeneralG62.full_ground_lower
#print axioms CollatzFormal.GeneralG62.actualBox_tendsto_full
