import CollatzFormal.GeneralG63OffResonantGap

open scoped BigOperators
namespace CollatzFormal.GeneralG64
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG21 CollatzFormal.GeneralG24
open CollatzFormal.GeneralG29 CollatzFormal.GeneralG31 CollatzFormal.GeneralG44
open CollatzFormal.GeneralG60 CollatzFormal.GeneralG62 CollatzFormal.GeneralG63

noncomputable def geom (beta : ℝ) : ℝ :=
  Real.exp (-beta*Real.log 2)/(1-Real.exp (-beta*Real.log 2))

noncomputable def positivePressure (beta t : ℝ) : ℝ :=
  max (t*Real.log 3+Real.log (geom beta)) (Real.log (geom (beta-t)))

theorem geom_q_lt_one (beta : ℝ) (hb : 0 < beta) : Real.exp (-beta*Real.log 2) < 1 := by
  rw [← Real.exp_zero]
  apply Real.exp_lt_exp.mpr
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hb) (Real.log_pos (by norm_num))

theorem geom_pos (beta : ℝ) (hb : 0 < beta) : 0 < geom beta := by
  exact div_pos (Real.exp_pos _) (sub_pos.mpr (geom_q_lt_one beta hb))

theorem actualBox_positive_upper (M r : ℕ) (hr : 0 < r) (beta t : ℝ) (ht : 0 ≤ t) (hb : t < beta) :
    actualBox M r beta t ≤ Real.exp (t*(r:ℝ)*Real.log 3)*(geom beta)^r+(geom (beta-t))^r := by
  let q := Real.exp (-beta*Real.log 2)
  let p := Real.exp (-(beta-t)*Real.log 2)
  have hq : 0 ≤ q := Real.exp_nonneg _
  have hp : 0 ≤ p := Real.exp_nonneg _
  have hw : ∀ w ∈ wordBox M r, weight beta t w ≤
      Real.exp (t*(r:ℝ)*Real.log 3)*q^(valuationTotal w)+p^(valuationTotal w) := by
    intro w hw
    obtain ⟨hl,ha⟩ := (wordBox_mem M r w).mp hw
    have hK : 0 < valuationTotal w := by
      have h := positive_total_ge_length w (fun a ha' => (ha a ha').1)
      omega
    have hQ := denominator_pos w hK
    have hg : gap w=fixedGap r (valuationTotal w) := by
      unfold gap CollatzFormal.GeneralG13.signedGap fixedGap
      rw [hl]
    have hle := denominator_le_gap w
    rw [hg] at hle
    have hlQ := (Real.log_le_log (by exact_mod_cast hQ : 0 < (denominator w:ℝ)) (by exact_mod_cast hle)).trans (fixedGap_log_max_upper r _ hK)
    have h1 : weight beta t w ≤ Real.exp (-beta*(valuationTotal w:ℝ)*Real.log 2+t*max ((r:ℝ)*Real.log 3) ((valuationTotal w:ℝ)*Real.log 2)) := by
      unfold weight
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_left hlQ ht
      linarith
    apply h1.trans
    dsimp [q,p]
    rw [← exp_nat_weight,← exp_nat_weight,← Real.exp_add]
    rcases le_total ((r:ℝ)*Real.log 3) ((valuationTotal w:ℝ)*Real.log 2) with hh | hh
    · rw [max_eq_right hh]
      have he : -beta*(valuationTotal w:ℝ)*Real.log 2+t*((valuationTotal w:ℝ)*Real.log 2) = (-(beta-t)*Real.log 2)*(valuationTotal w:ℝ) := by ring
      rw [he]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
    · rw [max_eq_left hh]
      have he : -beta*(valuationTotal w:ℝ)*Real.log 2+t*((r:ℝ)*Real.log 3) = t*(r:ℝ)*Real.log 3+(-beta*Real.log 2)*(valuationTotal w:ℝ) := by ring
      rw [he]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
  unfold actualBox partition
  calc
    _ ≤ ∑ w ∈ wordBox M r, (Real.exp (t*(r:ℝ)*Real.log 3)*q^(valuationTotal w)+p^(valuationTotal w)) := Finset.sum_le_sum hw
    _ = Real.exp (t*(r:ℝ)*Real.log 3)*(∑ a ∈ Finset.range M,q^(a+1))^r+(∑ a ∈ Finset.range M,p^(a+1))^r := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,wordBox_geometric_partition,wordBox_geometric_partition]
    _ ≤ _ := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        exact pow_le_pow_left₀ (Finset.sum_nonneg (fun a _ => pow_nonneg hq _)) (finite_geometric_upper M q hq (geom_q_lt_one beta (ht.trans_lt hb))) r
      · exact pow_le_pow_left₀ (Finset.sum_nonneg (fun a _ => pow_nonneg hp _)) (finite_geometric_upper M p hp (geom_q_lt_one (beta-t) (sub_pos.mpr hb))) r

theorem full_positive_upper (r : ℕ) (hr : 0 < r) (beta t : ℝ) (ht : 0 ≤ t) (hb : t < beta) :
    fullPartition r beta t ≤ 2*Real.exp ((r:ℝ)*positivePressure beta t) := by
  have h := full_le_of_box_le r beta t _ (fun M => actualBox_positive_upper M r hr beta t ht hb)
  have hq := geom_pos beta (ht.trans_lt hb)
  have hp := geom_pos (beta-t) (sub_pos.mpr hb)
  have he : Real.exp (t*(r:ℝ)*Real.log 3)*(geom beta)^r = Real.exp ((r:ℝ)*(t*Real.log 3+Real.log (geom beta))) := by
    calc
      _ = Real.exp (t*(r:ℝ)*Real.log 3)*(Real.exp (Real.log (geom beta)))^r := by rw [Real.exp_log hq]
      _ = _ := by
        rw [← exp_nat_weight,← Real.exp_add]
        congr 1
        ring
  have he' : (geom (beta-t))^r = Real.exp ((r:ℝ)*Real.log (geom (beta-t))) := by
    calc
      _ = (Real.exp (Real.log (geom (beta-t))))^r := by rw [Real.exp_log hp]
      _ = _ := by rw [← exp_nat_weight,mul_comm (Real.log (geom (beta-t))) (r:ℝ)]
  rw [he,he'] at h
  apply h.trans
  have h1 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left (t*Real.log 3+Real.log (geom beta)) (Real.log (geom (beta-t)))) (show 0 ≤ (r:ℝ) by positivity))
  have h2 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_right (t*Real.log 3+Real.log (geom beta)) (Real.log (geom (beta-t)))) (show 0 ≤ (r:ℝ) by positivity))
  unfold positivePressure
  linarith only [h1,h2]

theorem full_positive_log_upper (r : ℕ) (beta t : ℝ) (ht : 0 ≤ t) (hb : t < beta) :
    fullPressure (r+1) beta t ≤ positivePressure beta t+Real.log 2/((r+1:ℕ):ℝ) := by
  have hd : 0 < beta-max t 0 := by rw [max_eq_left ht]; linarith
  have hZ := (Real.exp_pos _).trans_le (full_ground_lower r beta t hd)
  have h := Real.log_le_log hZ (full_positive_upper (r+1) (by omega) beta t ht hb)
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (Real.exp_pos _).ne',Real.log_exp] at h
  unfold fullPressure
  apply (div_le_iff₀ (by positivity : 0 < ((r+1:ℕ):ℝ))).2
  rw [add_mul,div_mul_cancel₀ _ (by positivity : ((r+1:ℕ):ℝ) ≠ 0)]
  linarith

end CollatzFormal.GeneralG64

#print axioms CollatzFormal.GeneralG64.geom_q_lt_one
#print axioms CollatzFormal.GeneralG64.geom_pos
#print axioms CollatzFormal.GeneralG64.actualBox_positive_upper
#print axioms CollatzFormal.GeneralG64.full_positive_upper
#print axioms CollatzFormal.GeneralG64.full_positive_log_upper
