import CollatzFormal.GeneralG74SurvivorWords

open scoped BigOperators
namespace CollatzFormal.GeneralG75
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG19 CollatzFormal.GeneralG31
open CollatzFormal.GeneralG44 CollatzFormal.GeneralG47 CollatzFormal.GeneralG74

theorem rotation_weight (u v : List ℕ) (beta t : ℝ) (hp : ∀ a ∈ u++v, 0 < a) :
    weight beta t (u++v)=weight beta t (v++u) := by
  unfold weight
  rw [actual_denominator_rotation u v hp]
  simp only [valuationTotal_append]
  rw [Nat.add_comm (valuationTotal u) (valuationTotal v)]

/-- A weighted surjection onto the survivor sector with a recorded seam.
Every fiber has at most r+1 elements; no distributional hypothesis is used. -/
theorem survivor_rotation_partition (r K : ℕ) (hr : 0 < r) (beta t : ℝ)
    (had : (K:ℝ)*Real.log 2 ≤ (r:ℝ)*Real.log 3) :
    sectorPartition r K beta t ≤ ((r+1:ℕ):ℝ)*survivorSector r K beta t := by
  classical
  let W := fixedWords r K
  let V := survivorWords r K
  have hsel : ∀ w : {w // w ∈ W}, ∃ u v : List ℕ, w.val=u++v ∧ v++u ∈ V :=
    fun w => survivor_rotation_exists r K hr w.val w.property had
  choose u v h using hsel
  let f : {w // w ∈ W} → ℕ × List ℕ := fun w => ((v w).length,v w++u w)
  let I := (Finset.range (r+1)).product V
  have hmem : ∀ w ∈ W.attach, f w ∈ I := by
    intro w _
    have hl := ((fixedWords_mem r K w.val).mp w.property).1
    rw [(h w).1,List.length_append] at hl
    have hv : (v w).length < r+1 := by omega
    change ((v w).length,v w++u w) ∈ (Finset.range (r+1)).product V
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hv, (h w).2⟩
  have hinj : Set.InjOn f (↑W.attach : Set {w // w ∈ W}) := by
    intro x hx y hy he
    have hseam : (v x).length=(v y).length := congrArg Prod.fst he
    have hrot : v x++u x=v y++u y := congrArg Prod.snd he
    apply Subtype.ext
    exact (h x).1.trans ((rotation_record_unique _ _ _ _ hseam hrot).trans (h y).1.symm)
  have hweight : ∀ w : {w // w ∈ W}, weight beta t w.val=weight beta t (f w).2 := by
    intro w
    have hp := ((fixedWords_mem r K w.val).mp w.property).2.2
    rw [(h w).1] at hp
    change weight beta t w.val=weight beta t (v w++u w)
    rw [(h w).1]
    exact rotation_weight _ _ beta t hp
  have hsub : W.attach.image f ⊆ I := by
    intro p hp
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hp
    exact hmem w hw
  calc
    sectorPartition r K beta t = ∑ w ∈ W, weight beta t w := by
      unfold sectorPartition
      apply Finset.sum_congr rfl
      intro w hw
      unfold weight
      rw [((fixedWords_mem r K w).mp hw).2.1]
    _ = ∑ w ∈ W.attach, weight beta t w.val := by
      symm
      apply Finset.sum_attach
    _ = ∑ w ∈ W.attach, weight beta t (f w).2 := by
      apply Finset.sum_congr rfl
      intro w _
      exact hweight w
    _ = ∑ p ∈ W.attach.image f, weight beta t p.2 := by
      symm
      rw [Finset.sum_image]
      exact hinj
    _ ≤ ∑ p ∈ I, weight beta t p.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => Real.exp_nonneg _)
    _ = _ := by
      dsimp [I,V]
      rw [Finset.sum_product]
      simp [survivorSector,partition,nsmul_eq_mul]

/-- This comparison is useful with the existing actual sector lower bounds. -/
theorem sector_le_scaled_survivor (r K : ℕ) (hr : 0 < r) (beta t : ℝ)
    (had : (K:ℝ)*Real.log 2 ≤ (r:ℝ)*Real.log 3) :
    sectorPartition r K beta t ≤ ((r+1:ℕ):ℝ)*survivorPartition r beta t := by
  exact (survivor_rotation_partition r K hr beta t had).trans
    (mul_le_mul_of_nonneg_left (survivorSector_le_partition r K beta t had) (Nat.cast_nonneg _))

noncomputable def scaledSurvivorPressure (r : ℕ) (beta t : ℝ) : ℝ :=
  Real.log (((r+1:ℕ):ℝ)*survivorPartition r beta t)/(r:ℝ)

theorem scaled_survivor_identity (r : ℕ) (beta t : ℝ) :
    scaledSurvivorPressure (r+1) beta t = survivorPressure (r+1) beta t +
      Real.log ((r+2:ℕ):ℝ)/((r+1:ℕ):ℝ) := by
  have hp : 0 < survivorPartition (r+1) beta t := (Real.exp_pos _).trans_le (survivor_ground_lower r beta t)
  unfold scaledSurvivorPressure survivorPressure
  rw [Real.log_mul (by positivity : (((r+1+1:ℕ):ℝ)) ≠ 0) hp.ne',add_div]
  ring

theorem survivor_ground_pressure (r : ℕ) (beta t : ℝ) :
    -beta*Real.log 2 ≤ survivorPressure (r+1) beta t := by
  have h := Real.log_le_log (Real.exp_pos _) (survivor_ground_lower r beta t)
  rw [Real.log_exp] at h
  unfold survivorPressure
  apply (le_div_iff₀ (by positivity : 0 < ((r+1:ℕ):ℝ))).2
  nlinarith only [h]

theorem rotation_log_budget (eps : ℝ) (he : 0 < eps) :
    ∃ N : ℕ, ∀ r ≥ N, Real.log ((r+2:ℕ):ℝ)/((r+1:ℕ):ℝ) ≤ eps := by
  let a := eps/2
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt ((a-1-Real.log a)/a)
  refine ⟨N,?_⟩
  intro r hr
  have hR : 0 < ((r+1:ℕ):ℝ) := by positivity
  have hN' : (N:ℝ) ≤ ((r+1:ℕ):ℝ) := by exact_mod_cast (show N ≤ r+1 by omega)
  have h := (div_lt_iff₀ ha).mp (hN.trans_le hN')
  have hl := CollatzFormal.GeneralG59.log_linear_budget ((r+2:ℕ):ℝ) a (by positivity) ha
  apply (div_le_iff₀ hR).2
  push_cast at h hl ⊢
  dsimp [a] at h hl
  nlinarith only [h,hl]

end CollatzFormal.GeneralG75

#print axioms CollatzFormal.GeneralG75.rotation_weight
#print axioms CollatzFormal.GeneralG75.survivor_rotation_partition
#print axioms CollatzFormal.GeneralG75.sector_le_scaled_survivor
#print axioms CollatzFormal.GeneralG75.scaled_survivor_identity
#print axioms CollatzFormal.GeneralG75.survivor_ground_pressure
#print axioms CollatzFormal.GeneralG75.rotation_log_budget
