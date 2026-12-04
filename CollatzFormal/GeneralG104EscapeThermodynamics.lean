import CollatzFormal.GeneralG83SurvivorGibbsBridge
import CollatzFormal.GeneralG103SignedDenominatorEscape

open scoped BigOperators
namespace CollatzFormal.GeneralG104
open CollatzFormal.GeneralG82 CollatzFormal.GeneralG83

/-- Escape field is exactly a diagonal direction in the existing Gibbs parameter space. -/
noncomputable def escapeObservable (i : State) : ℝ :=
  Real.log 2*exponent i-logDenominator i

noncomputable def escapePartition (S : Finset State) (beta t eta : ℝ) : ℝ :=
  ∑ i ∈ S, Real.exp (-beta*exponent i*Real.log 2+t*logDenominator i+eta*escapeObservable i)

theorem escape_partition_shift (S : Finset State) (beta t eta : ℝ) :
    escapePartition S beta t eta = jointPartition S exponent logDenominator (beta-eta) (t-eta) := by
  unfold escapePartition jointPartition
  apply Finset.sum_congr rfl
  intro i hi
  unfold escapeObservable
  congr 1
  ring

theorem actual_escape_partition_shift (r : ℕ) (beta t eta : ℝ) :
    escapePartition (states r) beta t eta = CollatzFormal.GeneralG74.survivorPartition r (beta-eta) (t-eta) := by
  rw [escape_partition_shift,survivor_joint_partition]

/-- Exact real-valued escape bound with the normalized signed fixed point. -/
theorem real_escape_bound (B D p n : ℝ) (hB : 0 < B) (hD : 0 < D)
    (h : 2*B ≤ D*n+|p|) :
    2*Real.exp (Real.log B-Real.log D)-|p|/D ≤ n := by
  rw [Real.exp_sub,Real.exp_log hB,Real.exp_log hD]
  have hh : (2*B-|p|)/D ≤ n := by
    apply (div_le_iff₀ hD).2
    nlinarith only [h]
  rw [sub_div,mul_div_assoc] at hh
  exact hh

/-- A strict escape-density margin beats a subexponential fixed-point cost. -/
theorem exponential_escape_margin (n e Q R delta : ℝ) (hR : 0 ≤ R) (hd : 0 < delta)
    (he : delta*R ≤ e) (hQ : Q ≤ Real.exp (delta*R/2))
    (hn : 2*Real.exp e-Q ≤ n) : Real.exp (delta*R/2) ≤ n := by
  have he1 := Real.exp_le_exp.mpr he
  have he2 : Real.exp (delta*R/2) ≤ Real.exp (delta*R) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg hd.le hR]
  linarith only [he1,he2,hQ,hn]

end CollatzFormal.GeneralG104

#print axioms CollatzFormal.GeneralG104.escape_partition_shift
#print axioms CollatzFormal.GeneralG104.actual_escape_partition_shift
#print axioms CollatzFormal.GeneralG104.real_escape_bound
#print axioms CollatzFormal.GeneralG104.exponential_escape_margin
