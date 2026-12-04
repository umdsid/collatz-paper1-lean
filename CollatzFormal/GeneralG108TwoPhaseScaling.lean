import CollatzFormal.GeneralG107ActualEscapeResponse
import CollatzFormal.GeneralG95PhaseTilt

open scoped BigOperators
namespace CollatzFormal.GeneralG108
open CollatzFormal.GeneralG83 CollatzFormal.GeneralG91 CollatzFormal.GeneralG93 CollatzFormal.GeneralG95

/-- Algebraic probability bounds given errors in the two tilted masses. -/
 theorem phase_probability_bounds (L H l u : ℝ) (hL : 0 < L) (hl : 0 ≤ l)
    (hlo : l*L ≤ H) (hhi : H ≤ u*L) :
    l/(1+l) ≤ H/(L+H) ∧ H/(L+H) ≤ u/(1+u) := by
  have hH : 0 ≤ H := (mul_nonneg hl hL.le).trans hlo
  have hu : 0 ≤ u := by
    by_contra hn
    have hneg := mul_neg_of_neg_of_pos (lt_of_not_ge hn) hL
    linarith
  have hp : 0 < L+H := by linarith
  have hpl : 0 < 1+l := by linarith
  have hpu : 0 < 1+u := by linarith
  constructor
  · apply (div_le_div_iff₀ hpl hp).2
    nlinarith only [hlo]
  · apply (div_le_div_iff₀ hp hpu).2
    nlinarith only [hhi]

/-- Finite-size crossover bounds for actual survivor partitions, with x≥0. -/
 theorem actual_positive_crossover (r : ℕ) (eps beta t x : ℝ)
    (hx : 0 ≤ x) (he : 2*eps < Real.log 3)
    (hz : balance (r+1) eps beta t = 0)
    (hp : 0 < phaseZ (lowStates (r+1) eps) beta t) :
    let R := ((r+1:ℕ):ℝ)
    let L := phaseZ (lowStates (r+1) eps) beta (t+x/R)
    let H := phaseZ (highStates (r+1) eps) beta (t+x/R)
    Real.exp (x*(Real.log 3-2*eps))/(1+Real.exp (x*(Real.log 3-2*eps))) ≤ H/(L+H) ∧
      H/(L+H) ≤ Real.exp (x*Real.log 3)/(1+Real.exp (x*Real.log 3)) := by
  let R := ((r+1:ℕ):ℝ)
  let q := x/R
  have hR : 0 < R := by dsimp [R]; positivity
  have hq : 0 ≤ q := div_nonneg hx hR.le
  have hqR : q*R = x := div_mul_cancel₀ _ hR.ne'
  let P := phaseZ (lowStates (r+1) eps) beta t
  let L := phaseZ (lowStates (r+1) eps) beta (t+q)
  let H := phaseZ (highStates (r+1) eps) beta (t+q)
  have hP : 0 < P := hp
  have heq : phaseZ (highStates (r+1) eps) beta t = P := by
    unfold balance at hz
    dsimp [P]
    linarith
  have hL := low_tilt r eps beta t q hq
  have hH := high_tilt r eps beta t q hq
  change P ≤ L ∧ L ≤ Real.exp (q*(R*eps))*P at hL
  rw [heq] at hH
  change Real.exp (q*(R*(Real.log 3-eps)))*P ≤ H ∧ H ≤ Real.exp (q*(R*Real.log 3))*P at hH
  have h1 : q*(R*eps) = x*eps := by rw [← mul_assoc,hqR]
  have h2 : q*(R*(Real.log 3-eps)) = x*(Real.log 3-eps) := by rw [← mul_assoc,hqR]
  have h3 : q*(R*Real.log 3) = x*Real.log 3 := by rw [← mul_assoc,hqR]
  rw [h1] at hL
  rw [h2,h3] at hH
  have hlo : Real.exp (x*(Real.log 3-2*eps))*L ≤ H := by
    calc
      _ ≤ Real.exp (x*(Real.log 3-2*eps))*(Real.exp (x*eps)*P) :=
        mul_le_mul_of_nonneg_left hL.2 (Real.exp_nonneg _)
      _ = Real.exp (x*(Real.log 3-eps))*P := by
        rw [← mul_assoc, ← Real.exp_add]
        rw [show x*(Real.log 3-2*eps)+x*eps = x*(Real.log 3-eps) by ring]
      _ ≤ H := hH.1
  have hhi : H ≤ Real.exp (x*Real.log 3)*L :=
    hH.2.trans (mul_le_mul_of_nonneg_left hL.1 (Real.exp_nonneg _))
  exact phase_probability_bounds L H _ _ (hP.trans_le hL.1) (Real.exp_nonneg _) hlo hhi

/-- Exact moment/variance of a two-point mixture; p is the fluid mass. -/
 theorem two_point_variance (p l h : ℝ) :
    (1-p)*l^2+p*h^2-((1-p)*l+p*h)^2 = p*(1-p)*(h-l)^2 := by ring

 theorem balanced_two_point_variance (l h : ℝ) :
    (1-(1/2:ℝ))*l^2+(1/2:ℝ)*h^2-((1-(1/2:ℝ))*l+(1/2:ℝ)*h)^2 = (h-l)^2/4 := by ring

/-- A finite test-function error estimate, usable with a two-endpoint rounding
map and an error budget on the intermediate phase. -/
theorem weighted_approximation {ι : Type*} (S : Finset ι) (p F G e : ι → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i) (he : ∀ i ∈ S, |F i - G i| ≤ e i) :
    |(∑ i ∈ S, p i * F i) - (∑ i ∈ S, p i * G i)| ≤ ∑ i ∈ S, p i * e i := by
  rw [← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  apply abs_le.mpr
  constructor
  · rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have h := (abs_le.mp (he i hi)).1
    have h' := mul_le_mul_of_nonneg_left h (hp i hi)
    simpa only [mul_neg] using h'
  · apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (abs_le.mp (he i hi)).2 (hp i hi)

end CollatzFormal.GeneralG108

#print axioms CollatzFormal.GeneralG108.phase_probability_bounds
#print axioms CollatzFormal.GeneralG108.actual_positive_crossover
#print axioms CollatzFormal.GeneralG108.two_point_variance
#print axioms CollatzFormal.GeneralG108.balanced_two_point_variance
#print axioms CollatzFormal.GeneralG108.weighted_approximation
