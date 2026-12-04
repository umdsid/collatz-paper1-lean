import CollatzFormal.GeneralG03AdaptiveCost
import CollatzFormal.GeneralG18AdaptiveThreshold
import CollatzFormal.GeneralG20FiniteRecordCount

open scoped BigOperators
namespace CollatzFormal.GeneralG26
open CollatzFormal.GeneralG03 CollatzFormal.GeneralG18 CollatzFormal.GeneralG20

theorem per_record_exponential_bound (r n l s sp c m h delta T : ℝ)
    (hr : r = n+l) (hl : 0 ≤ l) (hd : 0 ≤ delta)
    (hc : 0 ≤ c) (hc1 : c*m ≤ s) (hc2 : c*h ≤ sp)
    (hcross : T < l*m+delta*h) (N : ℝ) (hN : N ≤ n*s-delta*sp) :
    Real.exp N ≤ Real.exp (r*s-c*T) := by
  have he := entropy_cost c m s h sp l delta hl hd hc1 hc2
  have hcross' := mul_le_mul_of_nonneg_left hcross.le hc
  have hr' : r*s = n*s+l*s := by rw [hr]; ring
  apply Real.exp_le_exp.mpr
  linarith

theorem weighted_prefix_exponent (K P n r beta u h V R L : ℝ)
    (hb : 0 ≤ beta) (hu : 0 ≤ u) (hh : 0 ≤ h)
    (hK : P+r-n ≤ K) (hP : P*h ≤ V+R+L) :
    -beta*K*h-u*V ≤ -beta*(r-n)*h-(beta+u)*P*h+u*(R+L) := by
  have h1 := mul_le_mul_of_nonneg_right hK (mul_nonneg hb hh)
  have h2 := mul_le_mul_of_nonneg_left hP hu
  nlinarith only [h1,h2]

theorem record_bucket_aggregate {I : Type*} (S : Finset I) (N : I → ℝ)
    (r s c T : ℝ) (hN : ∀ i ∈ S, N i ≤ Real.exp (r*s-c*T)) :
    ∑ i ∈ S, N i ≤ (S.card : ℝ)*Real.exp (r*s-c*T) := by
  exact exponential_bucket_bound S N r s c T hN

end CollatzFormal.GeneralG26

#print axioms CollatzFormal.GeneralG26.per_record_exponential_bound
#print axioms CollatzFormal.GeneralG26.weighted_prefix_exponent
#print axioms CollatzFormal.GeneralG26.record_bucket_aggregate
