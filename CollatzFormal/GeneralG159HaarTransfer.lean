import CollatzFormal.GeneralG157IntervalCylinder
import CollatzFormal.GeneralG158FirstFailure
import CollatzFormal.GeneralG79SurvivorPressureLimit

open scoped BigOperators
namespace CollatzFormal.GeneralG159

/-- Weighted finite interval transfer, with exact cylinder count errors as input. -/
theorem weighted_transfer {α : Type*} (S : Finset α) (f p count : α → ℝ) (M B : ℝ)
    (hM : 0 < M) (hf : ∀ w ∈ S, 0 ≤ f w)
    (hc : ∀ w ∈ S, |count w-M*p w| ≤ 1)
    (hp : ∀ w ∈ S, 1 ≤ B*p w) :
    |(∑ w ∈ S, f w*(count w/M))-(∑ w ∈ S, f w*p w)| ≤
      (B/M)*(∑ w ∈ S, f w*p w) := by
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  have hpoint : ∀ w ∈ S, |f w*(count w/M)-f w*p w| ≤ B/M*(f w*p w) := by
    intro w hw
    have he : f w*(count w/M)-f w*p w = f w*((count w-M*p w)/M) := by field_simp [hM.ne'] <;> ring
    rw [he,abs_mul,abs_of_nonneg (hf w hw),abs_div,abs_of_pos hM]
    have h := (hc w hw).trans (hp w hw)
    have hh := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h hM.le) (hf w hw)
    convert hh using 1 <;> ring
  have hsum : |∑ w ∈ S, (f w*(count w/M)-f w*p w)| ≤ ∑ w ∈ S, |f w*(count w/M)-f w*p w| := by
    apply abs_le.mpr
    constructor
    · rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum (fun w _ => neg_abs_le _)
    · exact Finset.sum_le_sum (fun w _ => le_abs_self _)
  exact hsum.trans (Finset.sum_le_sum hpoint)

/-- Relative partition error controls the pressure difference, independently of the observable. -/
theorem pressure_error (Q Z r eta : ℝ) (hZ : 0 < Z) (hr : 0 < r)
    (he : 0 ≤ eta) (he1 : eta < 1) (h : |Q-Z| ≤ eta*Z) :
    0 < Q ∧ |Real.log Q/r-Real.log Z/r| ≤ (-Real.log (1-eta))/r := by
  have hbounds := abs_le.mp h
  have hlo : (1-eta)*Z ≤ Q := by nlinarith [hbounds.1]
  have hhi : Q ≤ (1+eta)*Z := by nlinarith [hbounds.2]
  have hp : 0 < Q := (mul_pos (by linarith) hZ).trans_le hlo
  refine ⟨hp,?_⟩
  have hl := Real.log_le_log (mul_pos (show 0 < 1-eta by linarith) hZ) hlo
  have hh := Real.log_le_log hp hhi
  rw [Real.log_mul (by linarith : 1-eta ≠ 0) hZ.ne'] at hl
  rw [Real.log_mul (by linarith : 1+eta ≠ 0) hZ.ne'] at hh
  have hs : (1+eta)*(1-eta) ≤ 1 := by nlinarith [sq_nonneg eta]
  have hslog := Real.log_le_log (mul_pos (show 0 < 1+eta by linarith) (show 0 < 1-eta by linarith)) hs
  rw [Real.log_mul (by linarith : 1+eta ≠ 0) (by linarith : 1-eta ≠ 0),Real.log_one] at hslog
  apply abs_le.mpr
  constructor
  · rw [← sub_div,← neg_div]; exact div_le_div_of_nonneg_right (by linarith [hl]) hr.le
  · rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith [hh,hslog]) hr.le

/-- Pressure limit for actual interval averages once the discrepancy vanishes. -/
theorem transferred_pressure_limit (P R : ℕ → ℝ) (p : ℝ)
    (hP : Filter.Tendsto P Filter.atTop (nhds p))
    (herr : ∀ eps > 0, ∃ N : ℕ, ∀ n ≥ N, |R n-P n| ≤ eps) :
    Filter.Tendsto R Filter.atTop (nhds p) := by
  apply Metric.tendsto_atTop.2
  intro e he
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 hP (e/2) (by positivity)
  obtain ⟨M,hM⟩ := herr (e/2) (by positivity)
  refine ⟨max N M,?_⟩
  intro n hn
  have ha := hN n ((le_max_left _ _).trans hn)
  have hb := hM n ((le_max_right _ _).trans hn)
  rw [Real.dist_eq,abs_lt] at ha ⊢
  rw [abs_le] at hb
  constructor <;> linarith
end CollatzFormal.GeneralG159

#print axioms CollatzFormal.GeneralG159.weighted_transfer
#print axioms CollatzFormal.GeneralG159.pressure_error
#print axioms CollatzFormal.GeneralG159.transferred_pressure_limit
