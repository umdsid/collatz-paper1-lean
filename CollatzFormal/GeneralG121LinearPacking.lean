import CollatzFormal.GeneralG117MixturePacking
import CollatzFormal.GeneralG120DenominatorFiber

namespace CollatzFormal.GeneralG121
open CollatzFormal.GeneralG117

/-- Packing within one fixed reduced-denominator fiber. -/
theorem linear_packing (C : ℕ → ℝ) (G Q W : ℝ) (m : ℕ)
    (hQ : 0 < Q) (hW : C m-C 0 ≤ W)
    (hp : ∀ i < m, G ≤ Q*(C (i+1)-C i)) :
    (m : ℝ)*G ≤ Q*W := by
  have hs : ∀ i < m, G/Q ≤ C (i+1)-C i := by
    intro i hi
    apply (div_le_iff₀ hQ).2
    simpa only [mul_comm] using hp i hi
  have ht := chain_spacing C (G/Q) m hs
  have hh : (m : ℝ)*G/Q ≤ W := by
    calc
      _ = (m : ℝ)*(G/Q) := by ring
      _ ≤ W := ht.trans hW
  simpa only [mul_comm] using (div_le_iff₀ hQ).1 hh

theorem linear_count (C : ℕ → ℝ) (G Q W : ℝ) (m : ℕ)
    (hG : 0 < G) (hQ : 0 < Q) (hW : C m-C 0 ≤ W)
    (hp : ∀ i < m, G ≤ Q*(C (i+1)-C i)) :
    (m : ℝ)+1 ≤ 1+Q*W/G := by
  have h := linear_packing C G Q W m hQ hW hp
  have hh : (m : ℝ) ≤ Q*W/G := (le_div_iff₀ hG).2 h
  linarith

theorem single_per_bucket (m : ℕ) (G Q W : ℝ)
    (hG : 0 < G) (hp : (m : ℝ)*G ≤ Q*W)
    (hgap : Q*W < G) : m = 0 := by
  by_contra hn
  have hm : (1 : ℝ) ≤ (m : ℝ) := by
    have hmN : 1 ≤ m := by omega
    exact_mod_cast hmN
  have hh := mul_le_mul_of_nonneg_right hm hG.le
  simp only [one_mul] at hh
  linarith only [hh,hp,hgap]

end CollatzFormal.GeneralG121

#print axioms CollatzFormal.GeneralG121.linear_packing
#print axioms CollatzFormal.GeneralG121.linear_count
#print axioms CollatzFormal.GeneralG121.single_per_bucket
