import CollatzFormal.GeneralG42IntegratedDeletion

namespace CollatzFormal.GeneralG43
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG13 CollatzFormal.GeneralG21
open CollatzFormal.GeneralG24 CollatzFormal.GeneralG25 CollatzFormal.GeneralG42

noncomputable def slope (r K : ℕ) : ℝ := (K:ℝ)/(r:ℝ)
noncomputable def growthScale (k : ℝ) : ℝ := max (Real.log 3) (k*Real.log 2)
noncomputable def deletionCoeff (k : ℝ) : ℝ :=
  min (entropy k/growthScale k) ((Real.log k-Real.log (k-1))/Real.log 2)

noncomputable def divisorWords (r K d : ℕ) : Finset (List ℕ) := by
  classical
  exact (wordBox K r).filter (fun w => valuationTotal w=K ∧ d ∣ (signedGap w).natAbs ∧ d ∣ translation w)

theorem divisorWords_mem (r K d : ℕ) (w : List ℕ) :
    w ∈ divisorWords r K d ↔ w.length=r ∧ valuationTotal w=K ∧
      (∀ a ∈ w, 0 < a) ∧ d ∣ (signedGap w).natAbs ∧ d ∣ translation w := by
  classical
  unfold divisorWords
  rw [Finset.mem_filter,wordBox_mem]
  constructor
  · rintro ⟨⟨hl,hp⟩,ht,hg,hc⟩
    exact ⟨hl,ht,fun a ha => (hp a ha).1,hg,hc⟩
  · rintro ⟨hl,ht,hp,hg,hc⟩
    refine ⟨⟨hl,fun a ha => ⟨hp a ha,?_⟩⟩,ht,hg,hc⟩
    rw [← ht]
    exact valuation_le_total w a ha

theorem entropy_nonnegative_interior (k : ℝ) (hk : 1 < k) : 0 ≤ entropy k := by
  have h1 : 0 ≤ Real.log k := Real.log_nonneg hk.le
  have h2 : Real.log (k-1) ≤ Real.log k := Real.log_le_log (by linarith) (by linarith)
  have h3 := mul_nonneg (show 0 ≤ k-1 by linarith) (sub_nonneg.mpr h2)
  unfold entropy
  nlinarith only [h1,h3]

theorem deletionCoeff_bounds (k : ℝ) (hk : 1 < k) :
    0 ≤ deletionCoeff k ∧ deletionCoeff k*growthScale k ≤ entropy k ∧
      deletionCoeff k*Real.log 2 ≤ Real.log k-Real.log (k-1) := by
  have hh : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm : 0 < growthScale k := (Real.log_pos (by norm_num : (1:ℝ)<3)).trans_le (le_max_left _ _)
  have hs := entropy_nonnegative_interior k hk
  have ht : 0 ≤ Real.log k-Real.log (k-1) := sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))
  unfold deletionCoeff
  refine ⟨le_min (div_nonneg hs hm.le) (div_nonneg ht hh.le),?_,?_⟩
  · have h := mul_le_mul_of_nonneg_right (min_le_left (entropy k/growthScale k) ((Real.log k-Real.log (k-1))/Real.log 2)) hm.le
    have he : entropy k/growthScale k*growthScale k=entropy k := by field_simp [hm.ne']
    rwa [he] at h
  · have h := mul_le_mul_of_nonneg_right (min_le_right (entropy k/growthScale k) ((Real.log k-Real.log (k-1))/Real.log 2)) hh.le
    have he : (Real.log k-Real.log (k-1))/Real.log 2*Real.log 2=Real.log k-Real.log (k-1) := by field_simp [hh.ne']
    rwa [he] at h

/-- Concrete per-divisor bound for the entire positive alphabet at fixed total.
The entropy coefficient, slope and word set are defined, not supplied. -/
theorem actual_per_divisor_bound (r K d : ℕ) (hr : 0 < r) (hK : r<K) (hd : 0 < d) :
    ((divisorWords r K d).card:ℝ) ≤ (((r+1:ℕ):ℝ)^2*((K+1:ℕ):ℝ)^2)*
      Real.exp ((r:ℝ)*entropy (slope r K)-deletionCoeff (slope r K)*
        (Real.log (d:ℝ)-Real.log (r:ℝ))) := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hK' : (r:ℝ)<(K:ℝ) := by exact_mod_cast hK
  have hk : 1 < slope r K := by unfold slope; apply (lt_div_iff₀ hr').2; simpa using hK'
  have he : (K:ℝ)=(r:ℝ)*slope r K := by unfold slope; field_simp [hr'.ne'] <;> ring
  obtain ⟨hc,hc1,hc2⟩ := deletionCoeff_bounds (slope r K) hk
  exact integrated_per_divisor (divisorWords r K d) r K d (slope r K)
    (growthScale (slope r K)) (deletionCoeff (slope r K)) hr hd hk he
    (le_max_left _ _) (le_max_right _ _) hc hc1 hc2
    (fun w hw => (divisorWords_mem r K d w).mp hw)

theorem equal_length_total_all_one (w : List ℕ) (hp : ∀ a ∈ w, 0<a)
    (he : valuationTotal w=w.length) : w=List.replicate w.length 1 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have ha := hp a (by simp)
    have ht : ∀ b ∈ w, 0<b := fun b hb => hp b (List.mem_cons_of_mem _ hb)
    have hb := positive_total_ge_length w ht
    simp only [valuationTotal,List.length_cons] at he
    have ha' : a=1 := by omega
    have he' : valuationTotal w=w.length := by omega
    rw [ha',List.length_cons,List.replicate_succ,← ih ht he']

theorem equal_length_total_count (r d : ℕ) : (divisorWords r r d).card ≤ 1 := by
  have hsub : divisorWords r r d ⊆ ({List.replicate r 1}:Finset (List ℕ)) := by
    intro w hw
    obtain ⟨hl,ht,hp,_,_⟩ := (divisorWords_mem r r d w).mp hw
    have he := equal_length_total_all_one w hp (ht.trans hl.symm)
    rw [hl] at he
    simpa using he
  simpa using Finset.card_le_card hsub

theorem deletionCoeff_le_one (k : ℝ) (hk : 1 < k) : deletionCoeff k ≤ 1 := by
  have h := entropy_tangent 2 k (by norm_num) hk
  have hE : entropy k ≤ k*Real.log 2 := by
    have he : entropy 2 = 2*Real.log 2 := by norm_num [entropy,Real.log_one]
    rw [he] at h
    norm_num [Real.log_one] at h
    linarith
  have hm : 0 < growthScale k := (Real.log_pos (by norm_num : (1:ℝ)<3)).trans_le (le_max_left _ _)
  unfold deletionCoeff
  apply (min_le_left _ _).trans
  apply (div_le_iff₀ hm).2
  rw [one_mul]
  change entropy k ≤ max (Real.log 3) (k*Real.log 2)
  exact hE.trans (le_max_right (Real.log 3) (k*Real.log 2))

/-- Explicit polynomial prefactor with the canonical coefficient. -/
theorem actual_per_divisor_polynomial (r K d : ℕ) (hr : 0 < r) (hK : r<K) (hd : 0 < d) :
    ((divisorWords r K d).card:ℝ) ≤
      ((r:ℝ)*(((r+1:ℕ):ℝ)^2*((K+1:ℕ):ℝ)^2))*
      Real.exp ((r:ℝ)*entropy (slope r K)-deletionCoeff (slope r K)*Real.log (d:ℝ)) := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hK' : (r:ℝ)<(K:ℝ) := by exact_mod_cast hK
  have hk : 1 < slope r K := by unfold slope; apply (lt_div_iff₀ hr').2; simpa using hK'
  have hc := deletionCoeff_le_one (slope r K) hk
  have hl : 0 ≤ Real.log (r:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ r by omega))
  have hpow : Real.exp (deletionCoeff (slope r K)*Real.log (r:ℝ)) ≤ (r:ℝ) := by
    calc
      _ ≤ Real.exp (Real.log (r:ℝ)) := Real.exp_le_exp.mpr (by simpa using mul_le_mul_of_nonneg_right hc hl)
      _ = _ := Real.exp_log hr'
  have h := actual_per_divisor_bound r K d hr hK hd
  let A : ℝ := (((r+1:ℕ):ℝ)^2*((K+1:ℕ):ℝ)^2)
  let E : ℝ := (r:ℝ)*entropy (slope r K)-deletionCoeff (slope r K)*Real.log (d:ℝ)
  have he : (r:ℝ)*entropy (slope r K)-deletionCoeff (slope r K)*(Real.log (d:ℝ)-Real.log (r:ℝ)) =
      E+deletionCoeff (slope r K)*Real.log (r:ℝ) := by dsimp [E]; ring
  rw [he,Real.exp_add] at h
  calc
    _ ≤ A*(Real.exp E*Real.exp (deletionCoeff (slope r K)*Real.log (r:ℝ))) := h
    _ ≤ A*(Real.exp E*(r:ℝ)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _)) (by dsimp [A]; positivity)
    _ = _ := by dsimp [A,E]; ring

end CollatzFormal.GeneralG43

#print axioms CollatzFormal.GeneralG43.divisorWords_mem
#print axioms CollatzFormal.GeneralG43.entropy_nonnegative_interior
#print axioms CollatzFormal.GeneralG43.deletionCoeff_bounds
#print axioms CollatzFormal.GeneralG43.actual_per_divisor_bound
#print axioms CollatzFormal.GeneralG43.equal_length_total_all_one
#print axioms CollatzFormal.GeneralG43.equal_length_total_count

#print axioms CollatzFormal.GeneralG43.deletionCoeff_le_one
#print axioms CollatzFormal.GeneralG43.actual_per_divisor_polynomial
