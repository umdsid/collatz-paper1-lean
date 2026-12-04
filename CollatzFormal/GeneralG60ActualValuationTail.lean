import CollatzFormal.GeneralG58UniformGapDivisors
import CollatzFormal.GeneralG48FinitePartition

open scoped BigOperators
namespace CollatzFormal.GeneralG60
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG21 CollatzFormal.GeneralG24
open CollatzFormal.GeneralG13 CollatzFormal.GeneralG29 CollatzFormal.GeneralG44 CollatzFormal.GeneralG58

noncomputable def weightedBoxTail (M r L : ℕ) (beta t : ℝ) : ℝ :=
    ∑ w ∈ (wordBox M r).filter (fun w => L ≤ valuationTotal w),
      Real.exp (-beta*(valuationTotal w:ℝ)*Real.log 2+t*Real.log (denominator w:ℝ))

theorem exp_nat_weight (a : ℝ) (n : ℕ) : Real.exp (a*(n:ℝ)) = (Real.exp a)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,mul_add,mul_one,Real.exp_add,ih,pow_succ]

theorem word_log_denominator_upper (M r : ℕ) (hr : 0 < r) (w : List ℕ)
    (hw : w ∈ wordBox M r) :
    0 ≤ Real.log (denominator w:ℝ) ∧ Real.log (denominator w:ℝ) ≤
      Real.log 2+(r:ℝ)*Real.log 3+(valuationTotal w:ℝ)*Real.log 2 := by
  obtain ⟨hl,hp⟩ := (wordBox_mem M r w).mp hw
  have ht := positive_total_ge_length w (fun a ha => (hp a ha).1)
  have hK : 0 < valuationTotal w := by omega
  have hq := denominator_pos w hK
  have hg : gap w=fixedGap r (valuationTotal w) := by
    unfold gap signedGap fixedGap
    rw [hl]
  have hle := denominator_le_gap w
  rw [hg] at hle
  refine ⟨Real.log_nonneg (by exact_mod_cast hq), ?_⟩
  exact (Real.log_le_log (by exact_mod_cast hq) (by exact_mod_cast hle)).trans (fixedGap_log_upper _ _ hK)

/-- Cutoff-uniform estimate on the actual finite boxes, for either sign of t.
The extra factor exp(max(t,0)*log 2) comes from using the sum rather than max
of the two multiplier powers. It is immaterial to the pressure. -/
theorem actual_weighted_box_tail (M r L : ℕ) (hr : 0 < r) (beta t : ℝ)
    (hdelta : 0 < beta-max t 0) :
    weightedBoxTail M r L beta t ≤
      Real.exp (max t 0*(Real.log 2+(r:ℝ)*Real.log 3) - (beta-max t 0)/2*(L:ℝ)*Real.log 2)*
      (Real.exp (-(beta-max t 0)/2*Real.log 2)/(1-Real.exp (-(beta-max t 0)/2*Real.log 2)))^r := by
  let T := max t 0
  let delta := beta-T
  let q := Real.exp (-delta/2*Real.log 2)
  let C := Real.exp (T*(Real.log 2+(r:ℝ)*Real.log 3)-delta/2*(L:ℝ)*Real.log 2)
  have hT : 0 ≤ T := le_max_right _ _
  have hh : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : 0 < delta := hdelta
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    dsimp [q]
    rw [← Real.exp_zero]
    apply Real.exp_lt_exp.mpr
    exact mul_neg_of_neg_of_pos (by linarith) hh
  have hweight : ∀ w ∈ (wordBox M r).filter (fun w => L ≤ valuationTotal w),
      Real.exp (-beta*(valuationTotal w:ℝ)*Real.log 2+t*Real.log (denominator w:ℝ)) ≤ C*q^(valuationTotal w) := by
    intro w hw
    obtain ⟨hw',hL⟩ := Finset.mem_filter.mp hw
    obtain ⟨hn,hupper⟩ := word_log_denominator_upper M r hr w hw'
    have h1 := mul_le_mul_of_nonneg_right (le_max_left t 0) hn
    have h2 := mul_le_mul_of_nonneg_left hupper hT
    have hL' : (L:ℝ) ≤ (valuationTotal w:ℝ) := by exact_mod_cast hL
    have h3 := mul_le_mul_of_nonneg_right hL' (show 0 ≤ delta/2*Real.log 2 by positivity)
    dsimp [C,q]
    rw [← exp_nat_weight,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp [delta,T] at h3 ⊢
    change t*Real.log (denominator w:ℝ) ≤ T*Real.log (denominator w:ℝ) at h1
    change T*Real.log (denominator w:ℝ) ≤ T*(Real.log 2+(r:ℝ)*Real.log 3+(valuationTotal w:ℝ)*Real.log 2) at h2
    dsimp [T] at h1 h2
    nlinarith only [h1,h2,h3]
  change weightedBoxTail M r L beta t ≤ C*(q/(1-q))^r
  unfold weightedBoxTail
  calc
    _ ≤ ∑ w ∈ (wordBox M r).filter (fun w => L ≤ valuationTotal w), C*q^(valuationTotal w) := Finset.sum_le_sum hweight
    _ = C*∑ w ∈ (wordBox M r).filter (fun w => L ≤ valuationTotal w), q^(valuationTotal w) := by rw [Finset.mul_sum]
    _ ≤ C*∑ w ∈ wordBox M r, q^(valuationTotal w) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun w _ _ => pow_nonneg hq.le _)
    _ = C*(∑ a ∈ Finset.range M, q^(a+1))^r := by rw [wordBox_geometric_partition]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg (fun a _ => pow_nonneg hq.le _)) (finite_geometric_upper M q hq.le hq1) r) (Real.exp_nonneg _)

end CollatzFormal.GeneralG60

#print axioms CollatzFormal.GeneralG60.exp_nat_weight
#print axioms CollatzFormal.GeneralG60.word_log_denominator_upper
#print axioms CollatzFormal.GeneralG60.actual_weighted_box_tail
