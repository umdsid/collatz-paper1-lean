import CollatzFormal.GeneralG20FiniteRecordCount
import CollatzFormal.GeneralG19DeletionRecord
import CollatzFormal.GeneralG21Rotation

open scoped BigOperators
namespace CollatzFormal.GeneralG23
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG13 CollatzFormal.GeneralG19

theorem separated_record_injective (u v p s t x y : List ℕ) (d : ℤ)
    (hseam : v.length = y.length)
    (hrot1 : v++u = p++s) (hrot2 : y++x = p++t)
    (hs : ∀ a ∈ s, 0 < a) (ht : ∀ a ∈ t, 0 < a)
    (hl : (u++v).length = (x++y).length)
    (hk : valuationTotal (u++v) = valuationTotal (x++y))
    (hK : 0 < valuationTotal (p++s)) (hd : 0 < d)
    (hg : d ∣ signedGap (p++s))
    (hb1 : (translation s : ℤ) < d) (hb2 : (translation t : ℤ) < d)
    (hc1 : d ∣ (translation (p++s) : ℤ))
    (hc2 : d ∣ (translation (p++t) : ℤ)) : u++v = x++y := by
  have hlen : (p++s).length = (p++t).length := by
    rw [← hrot1, ← hrot2]
    simp only [List.length_append] at hl ⊢
    omega
  have htot : valuationTotal (p++s) = valuationTotal (p++t) := by
    rw [← hrot1, ← hrot2]
    simp only [valuationTotal_append] at hk ⊢
    omega
  have he := record_suffix_unique p s t d hs ht hlen htot hK hd hg hb1 hb2 hc1 hc2
  apply rotation_record_unique u v x y hseam
  rw [hrot1,hrot2,he]

theorem prefix_entropy_to_record_weight (r n s c T D N : ℝ)
    (hc : 0 ≤ c) (hcross : T < D) (hn : N ≤ n*s)
    (hcost : n*s ≤ r*s-c*D) : N ≤ r*s-c*T := by
  have h := mul_le_mul_of_nonneg_left hcross.le hc
  linarith

/-- Actual finite record cardinality, once every admissible word is assigned
its rotation and a retained prefix. No injectivity assumption is needed. -/
theorem actual_record_count (W : Finset (List ℕ)) (R : Finset (ℕ × List ℕ))
    (u v p s : List ℕ → List ℕ) (r K : ℕ) (d : ℤ) (hd : 0 < d) (hK : 0 < K)
    (hsplit : ∀ w ∈ W, w = u w ++ v w)
    (hrot : ∀ w ∈ W, v w ++ u w = p w ++ s w)
    (hlen : ∀ w ∈ W, w.length = r) (htotal : ∀ w ∈ W, valuationTotal w = K)
    (hpositive : ∀ w ∈ W, ∀ a ∈ s w, 0 < a)
    (hgap : ∀ w ∈ W, d ∣ signedGap (p w ++ s w))
    (hbelow : ∀ w ∈ W, (translation (s w) : ℤ) < d)
    (hdiv : ∀ w ∈ W, d ∣ (translation (p w ++ s w) : ℤ))
    (hrec : ∀ w ∈ W, ((v w).length,p w) ∈ R) : W.card ≤ R.card := by
  classical
  apply CollatzFormal.GeneralG20.record_card_bound W R (fun w => ((v w).length,p w)) hrec
  intro w hw z hz he
  have hwp : w ∈ W := hw
  have hzp : z ∈ W := hz
  have hseam : (v w).length = (v z).length := congrArg Prod.fst he
  have hpre : p w = p z := congrArg Prod.snd he
  have hrot2 : v z ++ u z = p w ++ s z := by rw [hpre]; exact hrot z hzp
  have hlen' : (u w++v w).length = (u z++v z).length := by
    rw [← hsplit w hwp,← hsplit z hzp,hlen w hwp,hlen z hzp]
  have htotal' : valuationTotal (u w++v w) = valuationTotal (u z++v z) := by
    rw [← hsplit w hwp,← hsplit z hzp,htotal w hwp,htotal z hzp]
  have hK' : 0 < valuationTotal (p w++s w) := by
    rw [← hrot w hwp, valuationTotal_append]
    have h := htotal w hwp
    rw [hsplit w hwp,valuationTotal_append] at h
    omega
  have hdiv2 : d ∣ (translation (p w++s z) : ℤ) := by rw [hpre]; exact hdiv z hzp
  have h := separated_record_injective (u w) (v w) (p w) (s w) (s z) (u z) (v z) d
    hseam (hrot w hwp) hrot2 (hpositive w hwp) (hpositive z hzp) hlen' htotal' hK' hd
    (hgap w hwp) (hbelow w hwp) (hbelow z hzp) (hdiv w hwp) hdiv2
  exact (hsplit w hwp).trans (h.trans (hsplit z hzp).symm)

end CollatzFormal.GeneralG23

#print axioms CollatzFormal.GeneralG23.separated_record_injective
#print axioms CollatzFormal.GeneralG23.prefix_entropy_to_record_weight
#print axioms CollatzFormal.GeneralG23.actual_record_count
