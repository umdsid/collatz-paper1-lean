import CollatzFormal.GeneralG66PositivePressureLimit

namespace CollatzFormal.GeneralG67
open CollatzFormal.GeneralG44 CollatzFormal.GeneralG59 CollatzFormal.GeneralG63

noncomputable def gapLoss (r K : ℕ) : ℝ :=
  max ((r:ℝ)*Real.log 3) ((K:ℝ)*Real.log 2)-Real.log (fixedGap r K:ℝ)

/-- Explicit external number-theoretic input, not an axiom declaration.
A logarithmic bound on bounded-slope sectors follows from a lower bound
for nonzero linear forms in log 2 and log 3. -/
def LogarithmicGapInput : Prop :=
  ∀ M : ℝ, 1 ≤ M → ∃ C : ℝ, 0 ≤ C ∧ ∀ r K : ℕ, 0 < r → r ≤ K →
    (K:ℝ) ≤ M*(r:ℝ) → gapLoss r K ≤ C*Real.log ((r:ℝ)+1)

theorem gapLoss_nonnegative (r K : ℕ) (hK : 0 < K) : 0 ≤ gapLoss r K := by
  exact sub_nonneg.mpr (fixedGap_log_max_upper r K hK)

theorem gapLoss_off_resonance (r K : ℕ)
    (h : Real.log 2 ≤ |(r:ℝ)*Real.log 3-(K:ℝ)*Real.log 2|) :
    gapLoss r K ≤ Real.log 2 := by
  unfold gapLoss
  linarith only [fixedGap_log_off_resonance r K h]

theorem gapLoss_subextensive (hgap : LogarithmicGapInput) (M eps : ℝ)
    (hM : 1 ≤ M) (he : 0 < eps) :
    ∃ N : ℕ, ∀ r K : ℕ, N ≤ r → 0 < r → r ≤ K → (K:ℝ) ≤ M*(r:ℝ) →
      gapLoss r K ≤ eps*(r:ℝ) := by
  obtain ⟨C,hC,hbound⟩ := hgap M hM
  let a := eps/(2*(C+1))
  have ha : 0 < a := by dsimp [a]; positivity
  have hC1 : 0 < C+1 := by linarith
  have hca : C*a ≤ eps/2 := by
    have hx : (C+1)*a=eps/2 := by dsimp [a]; field_simp [hC1.ne'] <;> ring
    linarith only [hx,ha]
  let B := C*(a-1-Real.log a)
  obtain ⟨N,hN⟩ := exists_nat_gt (2*B/eps)
  refine ⟨N,?_⟩
  intro r K hr hr0 hK hk
  have hr' : (N:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hsmall := (div_lt_iff₀ he).mp (hN.trans_le hr')
  have hl := log_linear_budget ((r:ℝ)+1) a (by positivity) ha
  have hcl := mul_le_mul_of_nonneg_left hl hC
  have hcr := mul_le_mul_of_nonneg_right hca (show 0 ≤ (r:ℝ) by positivity)
  dsimp [B] at hsmall
  nlinarith only [hbound r K hr0 hK hk,hsmall,hcl,hcr]

end CollatzFormal.GeneralG67

#print axioms CollatzFormal.GeneralG67.gapLoss_nonnegative
#print axioms CollatzFormal.GeneralG67.gapLoss_off_resonance
#print axioms CollatzFormal.GeneralG67.gapLoss_subextensive
