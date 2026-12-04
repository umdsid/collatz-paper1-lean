import CollatzFormal.GeneralG116DenominatorProduct

namespace CollatzFormal.GeneralG117

/-- A chain of m sorted points separated by a minimum real spacing. -/
theorem chain_spacing (C : ℕ → ℝ) (s : ℝ) (m : ℕ)
    (h : ∀ i < m, s ≤ C (i+1)-C i) :
    (m : ℝ)*s ≤ C m-C 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hprev := ih (fun i hi => h i (by omega))
    have hnext := h m (by omega)
    rw [Nat.cast_succ]
    linarith only [hprev,hnext]

/-- Quantitative packing of a sorted enumeration of small-denominator histories.
The pairwise arithmetic inequality supplies the separation premise. -/
theorem packing_bound (C : ℕ → ℝ) (G Q W : ℝ) (m : ℕ)
    (hQ : 0 < Q) (hW : C m-C 0 ≤ W)
    (hp : ∀ i < m, G ≤ Q^2*(C (i+1)-C i)) :
    (m : ℝ)*G ≤ Q^2*W := by
  have hq : 0 < Q^2 := by positivity
  have hs : ∀ i < m, G/Q^2 ≤ C (i+1)-C i := by
    intro i hi
    apply (div_le_iff₀ hq).2
    simpa [mul_comm] using hp i hi
  have ht := chain_spacing C (G/Q^2) m hs
  have hh : (m : ℝ)*G/Q^2 ≤ W := by
    calc
      _ = (m : ℝ)*(G/Q^2) := by ring
      _ ≤ W := ht.trans hW
  simpa only [mul_comm] using (div_le_iff₀ hq).1 hh

theorem packing_count (C : ℕ → ℝ) (G Q W : ℝ) (m : ℕ)
    (hG : 0 < G) (hQ : 0 < Q) (hW : C m-C 0 ≤ W)
    (hp : ∀ i < m, G ≤ Q^2*(C (i+1)-C i)) :
    (m : ℝ)+1 ≤ 1+Q^2*W/G := by
  have h := packing_bound C G Q W m hQ hW hp
  have hh : (m : ℝ) ≤ Q^2*W/G := (le_div_iff₀ hG).2 h
  linarith

end CollatzFormal.GeneralG117

#print axioms CollatzFormal.GeneralG117.chain_spacing
#print axioms CollatzFormal.GeneralG117.packing_bound
#print axioms CollatzFormal.GeneralG117.packing_count
