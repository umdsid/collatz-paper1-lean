import CollatzFormal.GeneralG108TwoPhaseScaling
import CollatzFormal.GeneralG112HigherResponse

namespace CollatzFormal.GeneralG114

/-- Exact centered moments of a balanced two-point law with separation d. -/
theorem balanced_even_moments (d : ℝ) :
    ((-d/2)^2+(d/2)^2)/2 = d^2/4 ∧
    ((-d/2)^4+(d/2)^4)/2 = d^4/16 ∧
    ((-d/2)^6+(d/2)^6)/2 = d^6/64 ∧
    ((-d/2)^8+(d/2)^8)/2 = d^8/256 := by
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem balanced_odd_moments (d : ℝ) (n : ℕ) :
    ((-d/2)^(2*n+1)+(d/2)^(2*n+1))/2 = 0 := by
  have h : -d/2 = -(d/2) := by ring
  have hl : (-(d/2))^(2*n+1) = ((d/2)^2)^n * (-(d/2)) := by
    rw [pow_succ, pow_mul, neg_sq]
  have hr : (d/2)^(2*n+1) = ((d/2)^2)^n * (d/2) := by
    rw [pow_succ, pow_mul]
  rw [h,hl,hr]
  ring

theorem balanced_cumulants (d : ℝ) :
    d^4/16 - 3*(d^2/4)^2 = -d^4/8 ∧
    d^6/64 - 15*(d^4/16)*(d^2/4) + 30*(d^2/4)^3 = d^6/4 ∧
    d^8/256 - 28*(d^6/64)*(d^2/4) - 35*(d^4/16)^2 +
      420*(d^4/16)*(d^2/4)^2 - 630*(d^2/4)^4 = -17*d^8/16 := by
  constructor
  · ring
  constructor <;> ring

theorem balanced_binder (d : ℝ) (hd : d ≠ 0) :
    1 - (d^4/16)/(3*(d^2/4)^2) = (2:ℝ)/3 := by
  field_simp [hd] <;> ring

/-- Cross covariance of any two observables on an arbitrary two-point law. -/
theorem two_point_cross_covariance (p x0 x1 y0 y1 : ℝ) :
    (1-p)*x0*y0+p*x1*y1 - ((1-p)*x0+p*x1)*((1-p)*y0+p*y1) =
      p*(1-p)*(x1-x0)*(y1-y0) := by ring

theorem covariance_rank_one_det (p dx dy : ℝ) :
    (p*(1-p)*dx^2)*(p*(1-p)*dy^2) - (p*(1-p)*dx*dy)^2 = 0 := by ring

theorem balanced_escape_coefficient (h g k : ℝ) :
    (1-(1/2:ℝ))*h^2+(1/2:ℝ)*(h*k-g)^2 -
      ((1-(1/2:ℝ))*h+(1/2:ℝ)*(h*k-g))^2 =
      (g-h*(k-1))^2/4 := by ring

/-- Equal-weight two-phase tilt; normalization is explicit. -/
theorem balanced_tilt_weight (g x : ℝ) :
    ((1/2:ℝ)*Real.exp (x*g)) /
      ((1/2:ℝ)+(1/2:ℝ)*Real.exp (x*g)) =
      Real.exp (x*g)/(1+Real.exp (x*g)) := by
  have hp : 0 < Real.exp (x*g) := Real.exp_pos _
  have hn : 1+Real.exp (x*g) ≠ 0 := by positivity
  have hn' : (1/2:ℝ)+(1/2:ℝ)*Real.exp (x*g) ≠ 0 := by positivity
  field_simp [hn,hn'] <;> ring

/-- Two histories with the same reduced denominator, but differing
denominators after the same continuation. Computation uses the exact
affine coefficients; the regression also checks the valuation traces. -/
theorem future_denominator_counterexample :
    (27-16 : ℕ) / Nat.gcd (27-16) 19 = 11 ∧
    (27-16 : ℕ) / Nat.gcd (27-16) 23 = 11 ∧
    (729-256 : ℕ) / Nat.gcd (729-256) (27*19+16*19) = 11 ∧
    (729-256 : ℕ) / Nat.gcd (729-256) (27*23+16*19) = 473 := by
  decide

end CollatzFormal.GeneralG114

#print axioms CollatzFormal.GeneralG114.balanced_even_moments
#print axioms CollatzFormal.GeneralG114.balanced_odd_moments
#print axioms CollatzFormal.GeneralG114.balanced_cumulants
#print axioms CollatzFormal.GeneralG114.balanced_binder
#print axioms CollatzFormal.GeneralG114.two_point_cross_covariance
#print axioms CollatzFormal.GeneralG114.covariance_rank_one_det
#print axioms CollatzFormal.GeneralG114.balanced_escape_coefficient
#print axioms CollatzFormal.GeneralG114.balanced_tilt_weight
#print axioms CollatzFormal.GeneralG114.future_denominator_counterexample
