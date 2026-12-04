import CollatzFormal.GeneralG124ConditionalEntropy

namespace CollatzFormal.GeneralG128

/-- Algebraic chain rule in both directions. -/
theorem mutual_bounds (HU HV HUV CU CV I a b : ℝ)
    (h1 : HUV = HV+CU) (h2 : HUV = HU+CV)
    (hi : I = HU+HV-HUV) (ha : CU ≤ a) (hb : CV ≤ b) :
    HU-a ≤ I ∧ HV-b ≤ I := by
  constructor <;> linarith

theorem marginal_difference (HU HV HUV CU CV a b : ℝ)
    (h1 : HUV = HV+CU) (h2 : HUV = HU+CV)
    (hcu : 0 ≤ CU) (hcv : 0 ≤ CV) (ha : CU ≤ a) (hb : CV ≤ b) :
    -b ≤ HU-HV ∧ HU-HV ≤ a := by
  constructor <;> linarith

/-- Vanishing conditional entropy alone does not force vanishing joint entropy. -/
theorem diagonal_entropy (H : ℝ) (h : 0 < H) :
    ∃ HU HV HUV CU CV I : ℝ,
      HUV = HV+CU ∧ HUV = HU+CV ∧ I = HU+HV-HUV ∧
      CU = 0 ∧ CV = 0 ∧ 0 < HUV := by
  refine ⟨H,H,H,0,0,H,?_,?_,?_,rfl,rfl,h⟩ <;> ring

end CollatzFormal.GeneralG128

#print axioms CollatzFormal.GeneralG128.mutual_bounds
#print axioms CollatzFormal.GeneralG128.marginal_difference
#print axioms CollatzFormal.GeneralG128.diagonal_entropy
