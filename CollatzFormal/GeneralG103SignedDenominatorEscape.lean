import CollatzFormal.GeneralG97ExactIntegerTrace

namespace CollatzFormal.GeneralG103
open CollatzFormal.GeneralG96 CollatzFormal.GeneralG97

/-- Explicit Bezout lift: an odd integer is coprime to every power of two. -/
theorem odd_bezout_pow (A : ℤ) (hA : Odd A) (k : ℕ) :
    ∃ u v : ℤ, u*A+v*(2:ℤ)^k=1 := by
  obtain ⟨a,ha⟩ := hA
  induction k with
  | zero => exact ⟨0,1,by norm_num⟩
  | succ k ih =>
    obtain ⟨u,v,h⟩ := ih
    refine ⟨u*A-a*2*u+v*(2:ℤ)^k,-a*v,?_⟩
    have hb : A-a*2=1 := by omega
    calc
      _ = (A-a*2)*(u*A+v*(2:ℤ)^k) := by rw [pow_succ] <;> ring
      _ = 1 := by rw [hb,h] <;> ring

/-- The factorization hypotheses explicitly encode the signed reduced fixed point p/D.
The nonreturn condition, not an expansion assumption, excludes the zero defect. -/
theorem signed_defect_divisible (A C D p n y d : ℤ) (K : ℕ)
    (hA : Odd A) (hD : Odd D) (hp : Odd p) (hy : Odd y)
    (hd : d ≠ 0) (hgap : (2:ℤ)^K-A=d*D) (hC : C=d*p)
    (hrel : (2:ℤ)^K*y=A*n+C) :
    (2:ℤ)^(K+1) ∣ D*n-p := by
  have hdef : (2:ℤ)^K*(D*y-p)=A*(D*n-p) := by
    calc
      _ = D*((2:ℤ)^K*y)-(2:ℤ)^K*p := by ring
      _ = D*(A*n+C)-(2:ℤ)^K*p := by rw [hrel]
      _ = A*(D*n-p)+D*C-((2:ℤ)^K-A)*p := by ring
      _ = _ := by rw [hC,hgap] <;> ring
  obtain ⟨a,ha⟩ := hD
  obtain ⟨b,hb⟩ := hy
  obtain ⟨c,hc⟩ := hp
  have hpar : D*y-p=2*(2*a*b+a+b-c) := by rw [ha,hb,hc] <;> ring
  have hmul : A*(D*n-p)=(2:ℤ)^(K+1)*(2*a*b+a+b-c) := by
    rw [← hdef,hpar,pow_succ] <;> ring
  obtain ⟨u,v,huv⟩ := odd_bezout_pow A hA (K+1)
  refine ⟨u*(2*a*b+a+b-c)+v*(D*n-p),?_⟩
  calc
    _ = (u*A+v*(2:ℤ)^(K+1))*(D*n-p) := by rw [huv] <;> ring
    _ = u*(A*(D*n-p))+v*(2:ℤ)^(K+1)*(D*n-p) := by ring
    _ = _ := by rw [hmul] <;> ring

/-- A return is the only way the signed reduced defect can vanish. -/
theorem zero_defect_return (A C D p n y d : ℤ) (K : ℕ)
    (hD : D ≠ 0) (hgap : (2:ℤ)^K-A=d*D) (hC : C=d*p)
    (hrel : (2:ℤ)^K*y=A*n+C) (hz : D*n-p=0) : y=n := by
  have hnp : D*n=p := by omega
  have hdiff : (2:ℤ)^K*(y-n)=0 := by
    calc
      _ = (2:ℤ)^K*y-(2:ℤ)^K*n := by ring
      _ = C-((2:ℤ)^K-A)*n := by rw [hrel] <;> ring
      _ = 0 := by rw [hC,hgap]; calc
        _ = d*(p-D*n) := by ring
        _ = 0 := by rw [hnp,sub_self,mul_zero]
  have hpow : (2:ℤ)^K ≠ 0 := by positivity
  have hh := (mul_eq_zero.mp hdiff).resolve_left hpow
  omega

theorem nonreturn_escape (A C D p n y d : ℤ) (K : ℕ)
    (hA : Odd A) (hD : Odd D) (hp : Odd p) (hy : Odd y)
    (hDp : 0 < D) (hn : 0 ≤ n) (hd : d ≠ 0)
    (hgap : (2:ℤ)^K-A=d*D) (hC : C=d*p)
    (hrel : (2:ℤ)^K*y=A*n+C) (hneq : y ≠ n) :
    (2:ℤ)^(K+1) ≤ D*n+|p| := by
  obtain ⟨z,hz⟩ := signed_defect_divisible A C D p n y d K hA hD hp hy hd hgap hC hrel
  have hz0 : z ≠ 0 := by
    intro he
    apply hneq
    apply zero_defect_return A C D p n y d K hDp.ne' hgap hC hrel
    rw [hz,he,mul_zero]
  have hb : 0 ≤ (2:ℤ)^(K+1) := by positivity
  have hDn : 0 ≤ D*n := mul_nonneg hDp.le hn
  have hlow : (2:ℤ)^(K+1) ≤ |D*n-p| := by
    rw [hz,abs_mul,abs_of_nonneg hb]
    have ho : 1 ≤ |z| := by
      rcases le_or_gt 0 z with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_neg h]; omega
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ho hb
  have hup : |D*n-p| ≤ D*n+|p| := by
    rw [abs_le]
    have h1 : p ≤ |p| := le_abs_self p
    have h2 : -p ≤ |p| := neg_le_abs p
    constructor <;> omega
  exact hlow.trans hup

/-- The block inequality uses the certified exact integer trace, not a rational orbit. -/
theorem word_nonreturn_escape (w : List ℕ) (D p n y d : ℤ)
    (ht : Trace w n y) (hA : Odd ((3:ℤ)^w.length))
    (hD : Odd D) (hp : Odd p) (hy : Odd y) (hDp : 0 < D) (hn : 0 ≤ n)
    (hd : d ≠ 0) (hgap : (2:ℤ)^w.sum-(3:ℤ)^w.length=d*D)
    (hC : (wordBlock w).add=d*p) (hneq : y ≠ n) :
    (2:ℤ)^(w.sum+1) ≤ D*n+|p| := by
  have hr := trace_affine w n y ht
  unfold CollatzFormal.GeneralG96.Rel at hr
  rw [word_num,word_den] at hr
  exact nonreturn_escape _ _ D p n y d w.sum hA hD hp hy hDp hn hd hgap hC hr hneq

end CollatzFormal.GeneralG103

#print axioms CollatzFormal.GeneralG103.odd_bezout_pow
#print axioms CollatzFormal.GeneralG103.signed_defect_divisible
#print axioms CollatzFormal.GeneralG103.zero_defect_return
#print axioms CollatzFormal.GeneralG103.nonreturn_escape
#print axioms CollatzFormal.GeneralG103.word_nonreturn_escape
