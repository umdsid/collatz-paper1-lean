import CollatzFormal.GeneralG14CyclicGcd
import CollatzFormal.GeneralG08SuffixRecovery

namespace CollatzFormal.GeneralG15
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG08 CollatzFormal.GeneralG13 CollatzFormal.GeneralG14

/-- Suffix reconstruction for an actual divisor of the multiplier gap,
with no supplied inverse witness. The deletion bound remains explicit. -/
theorem suffix_recovery_from_gap (p v w : List ℕ) (d : ℤ)
    (hv : ∀ a ∈ v, 0 < a) (hw : ∀ a ∈ w, 0 < a)
    (hl : v.length = w.length) (hk : valuationTotal v = valuationTotal w)
    (hK : 0 < valuationTotal (p++v))
    (hd : 0 < d) (hg : d ∣ signedGap (p++v))
    (hbv : (translation v : ℤ) < d) (hbw : (translation w : ℤ) < d)
    (hcv : d ∣ (translation (p++v) : ℤ))
    (hcw : d ∣ (translation (p++w) : ℤ)) : v = w := by
  obtain ⟨i,j,hu⟩ := gap_two_unit _ _ d hK hg
  obtain ⟨inv,k,hpow⟩ := unit_power d 2 i j (valuationTotal p) hu
  obtain ⟨s,hs⟩ := hcv
  obtain ⟨t,ht⟩ := hcw
  have h1 : (translation (p++v) : ℤ) = (3:ℤ)^v.length*(translation p : ℤ)+(2:ℤ)^(valuationTotal p)*(translation v : ℤ) := by exact_mod_cast translation_append p v
  have h2 : (translation (p++w) : ℤ) = (3:ℤ)^w.length*(translation p : ℤ)+(2:ℤ)^(valuationTotal p)*(translation w : ℤ) := by exact_mod_cast translation_append p w
  rw [hl] at h1
  apply deleted_suffix_unique v w d ((2:ℤ)^(valuationTotal p)) inv k ((3:ℤ)^w.length*(translation p : ℤ)) (s-t) hv hw hl hk hd hbv hbw hpow
  nlinarith only [h1,h2,hs,ht]

/-- The actual displacement has exactly the same common divisors with the
signed gap as the word translation. -/
theorem displacement_common_divisor (w : List ℕ) (n x d : ℤ)
    (hg : CollatzFormal.GeneralG10.Guarded w n x) (hK : 0 < valuationTotal w)
    (hd : d ∣ signedGap w) :
    (d ∣ (translation w : ℤ)) ↔ d ∣ x-n := by
  obtain ⟨i,j,hu⟩ := gap_two_unit _ _ d hK hd
  obtain ⟨v,z,hpow⟩ := unit_power d 2 i j (valuationTotal w) hu
  obtain ⟨c,hc⟩ := hd
  have ha := CollatzFormal.GeneralG10.guarded_affine w n x hg
  have he : (2:ℤ)^(valuationTotal w)*(x-n) = (translation w : ℤ)+signedGap w*n := by
    unfold signedGap
    nlinarith only [ha]
  constructor
  · rintro ⟨k,hk⟩
    apply (cancel_unit_divisibility d ((2:ℤ)^(valuationTotal w)) v z _ hpow).mp
    exact ⟨k+c*n,by rw [he,hk,hc]; ring⟩
  · intro hx
    obtain ⟨k,hk⟩ := (cancel_unit_divisibility d ((2:ℤ)^(valuationTotal w)) v z _ hpow).mpr hx
    refine ⟨k-c*n,?_⟩
    rw [hc] at he
    nlinarith only [he,hk]

end CollatzFormal.GeneralG15

#print axioms CollatzFormal.GeneralG15.suffix_recovery_from_gap
#print axioms CollatzFormal.GeneralG15.displacement_common_divisor
