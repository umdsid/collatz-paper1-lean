import CollatzFormal.GeneralG73AttractivePressureLimit

open scoped BigOperators
namespace CollatzFormal.GeneralG74
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG21 CollatzFormal.GeneralG22
open CollatzFormal.GeneralG24 CollatzFormal.GeneralG31 CollatzFormal.GeneralG43
open CollatzFormal.GeneralG44 CollatzFormal.GeneralG47 CollatzFormal.GeneralG40

/-- Affine multiplier survival, not survival of actual integer magnitudes. -/
def survives (w : List ℕ) : Prop :=
  ∀ j ≤ w.length, (prefixTotal w j:ℝ)*Real.log 2 ≤ (j:ℝ)*Real.log 3

noncomputable def survivorWords (r K : ℕ) : Finset (List ℕ) := by
  classical
  exact (fixedWords r K).filter survives

noncomputable def survivorSector (r K : ℕ) (beta t : ℝ) : ℝ :=
  partition (survivorWords r K) beta t

/-- The sum over all possible totals; the survivor constraint implies K ≤ 2r. -/
noncomputable def survivorPartition (r : ℕ) (beta t : ℝ) : ℝ :=
  ∑ K ∈ Finset.range (2*r+1), survivorSector r K beta t

noncomputable def survivorPressure (r : ℕ) (beta t : ℝ) : ℝ :=
  Real.log (survivorPartition r beta t)/(r:ℝ)

theorem log_three_le_two_log_two : Real.log 3 ≤ 2*Real.log 2 := by
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) ≤ (2:ℝ)^2)
  rw [Real.log_pow] at h
  norm_num at h
  exact h

theorem admissible_total_bound (r K : ℕ) (h : (K:ℝ)*Real.log 2 ≤ (r:ℝ)*Real.log 3) : K ≤ 2*r := by
  have hh : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h' := mul_le_mul_of_nonneg_left log_three_le_two_log_two (Nat.cast_nonneg r)
  have he : (K:ℝ) ≤ 2*(r:ℝ) := by
    by_contra hn
    have ht := mul_lt_mul_of_pos_right (lt_of_not_ge hn) hh
    nlinarith only [ht,h,h']
  exact_mod_cast he

theorem survivorWords_mem (r K : ℕ) (w : List ℕ) :
    w ∈ survivorWords r K ↔ w.length=r ∧ valuationTotal w=K ∧ (∀ a ∈ w, 0 < a) ∧ survives w := by
  classical
  simp only [survivorWords,Finset.mem_filter,fixedWords_mem]
  tauto

theorem survivor_total (r K : ℕ) (w : List ℕ) (hw : w ∈ survivorWords r K) :
    (K:ℝ)*Real.log 2 ≤ (r:ℝ)*Real.log 3 := by
  obtain ⟨hl,ht,_,hs⟩ := (survivorWords_mem r K w).mp hw
  have h := hs w.length (le_refl _)
  rwa [prefixTotal_full,ht,hl] at h

theorem survivorSector_zero_of_inadmissible (r K : ℕ) (beta t : ℝ)
    (h : ¬ (K:ℝ)*Real.log 2 ≤ (r:ℝ)*Real.log 3) : survivorSector r K beta t=0 := by
  have he : survivorWords r K=∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨w,hw⟩
    exact h (survivor_total r K w hw)
  simp [survivorSector,partition,he]

theorem survivorSector_le_sector (r K : ℕ) (beta t : ℝ) :
    survivorSector r K beta t ≤ sectorPartition r K beta t := by
  classical
  unfold survivorSector sectorPartition
  calc
    partition (survivorWords r K) beta t ≤ partition (fixedWords r K) beta t :=
      partition_mono _ _ _ _ (Finset.filter_subset _ _)
    _ = _ := by
      unfold partition
      apply Finset.sum_congr rfl
      intro w hw
      unfold weight
      rw [((fixedWords_mem r K w).mp hw).2.1]

theorem survivorSector_nonneg (r K : ℕ) (beta t : ℝ) : 0 ≤ survivorSector r K beta t := by
  exact Finset.sum_nonneg (fun w _ => Real.exp_nonneg _)

theorem survivorSector_le_partition (r K : ℕ) (beta t : ℝ)
    (h : (K:ℝ)*Real.log 2 ≤ (r:ℝ)*Real.log 3) :
    survivorSector r K beta t ≤ survivorPartition r beta t := by
  exact Finset.single_le_sum (f := fun k => survivorSector r k beta t)
    (fun k _ => survivorSector_nonneg r k beta t) (Finset.mem_range.mpr (by have h' := admissible_total_bound r K h; omega))

theorem all_one_prefix (r j : ℕ) (hj : j ≤ r) : prefixTotal (List.replicate r 1) j=j := by
  induction r generalizing j with
  | zero =>
    have he : j=0 := by omega
    subst j
    rfl
  | succ r ih =>
    cases j with
    | zero => exact prefixTotal_zero _
    | succ j =>
      rw [List.replicate_succ]
      change 1+prefixTotal (List.replicate r 1) j=j+1
      rw [ih j (by omega)]
      omega

theorem survivor_ground_lower (r : ℕ) (beta t : ℝ) :
    Real.exp (-beta*((r+1:ℕ):ℝ)*Real.log 2) ≤ survivorPartition (r+1) beta t := by
  have hlog : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
  have hw : List.replicate (r+1) 1 ∈ survivorWords (r+1) (r+1) := by
    apply (survivorWords_mem _ _ _).mpr
    refine ⟨by simp,CollatzFormal.GeneralG09.all_one_total _,?_,?_⟩
    · intro a ha
      have he : a=1 := by simpa using ha
      omega
    · intro j hj
      have hj' : j ≤ r+1 := by simpa using hj
      rw [all_one_prefix _ _ hj']
      exact mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg j)
  exact (ground_lower_unconditional _ r beta t hw).trans
    (survivorSector_le_partition _ _ _ _ (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)))

/-- Every positive fixed-total word below resonance has an actual survivor
rotation. This uses the centered walk, not a probabilistic assumption. -/
theorem survivor_rotation_exists (r K : ℕ) (hr : 0 < r) (w : List ℕ)
    (hw : w ∈ fixedWords r K) (had : (K:ℝ)*Real.log 2 ≤ (r:ℝ)*Real.log 3) :
    ∃ u v : List ℕ, w=u++v ∧ v++u ∈ survivorWords r K := by
  obtain ⟨hl,ht,hp⟩ := (fixedWords_mem r K w).mp hw
  obtain ⟨u,v,hs,hc⟩ := actual_nonpositive_rotation w
  have hl' : (v++u).length=r := by rw [hs,List.length_append] at hl; simp only [List.length_append]; omega
  have ht' : valuationTotal (v++u)=K := by rw [hs,valuationTotal_append] at ht; rw [valuationTotal_append]; omega
  have hp' : ∀ a ∈ v++u, 0 < a := by
    intro a ha
    apply hp a
    rw [hs]
    simp only [List.mem_append] at ha ⊢
    tauto
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  let k := CollatzFormal.GeneralG43.slope r K
  have hrel : (K:ℝ)=(r:ℝ)*k := by dsimp [k,CollatzFormal.GeneralG43.slope]; field_simp [hr'.ne'] <;> ring
  have hk : k*Real.log 2 ≤ Real.log 3 := by
    by_contra hn
    have hh := mul_lt_mul_of_pos_left (lt_of_not_ge hn) hr'
    rw [hrel] at had
    nlinarith only [hh,had]
  have hc' : ∀ j ≤ (v++u).length, centered (v++u) j ≤ 0 := by rw [hl',← hl]; exact hc
  have hpre := centered_prefix_real (v++u) k (by rw [hl']; exact hr) (by rw [hl',ht']; exact hrel) hc'
  refine ⟨u,v,hs,(survivorWords_mem _ _ _).mpr ⟨hl',ht',hp',?_⟩⟩
  intro j hj
  have h1 := mul_le_mul_of_nonneg_right (hpre j hj) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have h2 := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg j)
  nlinarith only [h1,h2]

end CollatzFormal.GeneralG74

#print axioms CollatzFormal.GeneralG74.log_three_le_two_log_two
#print axioms CollatzFormal.GeneralG74.admissible_total_bound
#print axioms CollatzFormal.GeneralG74.survivorWords_mem
#print axioms CollatzFormal.GeneralG74.survivor_total
#print axioms CollatzFormal.GeneralG74.survivorSector_zero_of_inadmissible
#print axioms CollatzFormal.GeneralG74.survivorSector_le_sector
#print axioms CollatzFormal.GeneralG74.survivorSector_nonneg
#print axioms CollatzFormal.GeneralG74.survivorSector_le_partition
#print axioms CollatzFormal.GeneralG74.all_one_prefix
#print axioms CollatzFormal.GeneralG74.survivor_ground_lower
#print axioms CollatzFormal.GeneralG74.survivor_rotation_exists
