import CollatzFormal.GeneralG103SignedDenominatorEscape

namespace CollatzFormal.GeneralG130

/-- Cancellation of a multiplier using an explicit Bezout witness. -/
theorem cancel_unit (d b x u v : ℤ)
    (hu : u*b+v*d=1) (h : d ∣ b*x) : d ∣ x := by
  obtain ⟨k,hk⟩ := h
  refine ⟨u*k+v*x,?_⟩
  calc
    x = (u*b+v*d)*x := by rw [hu,one_mul]
    _ = u*(b*x)+v*d*x := by ring
    _ = d*(u*k+v*x) := by rw [hk] <;> ring

theorem displacement_identity (A B C n y : ℤ)
    (hr : B*y=A*n+C) : C=(B-A)*n+B*(y-n) := by
  calc
    C = B*y-A*n := by rw [hr] <;> ring
    _ = _ := by ring

/-- Divisibility version of equality of the cancellation gcd and displacement gcd.
The unit premise is automatic for powers of two and the odd Collatz gap. -/
theorem cancellation_displacement_iff (A B C n y d u v : ℤ)
    (hr : B*y=A*n+C) (hg : d ∣ B-A) (hu : u*B+v*d=1) :
    d ∣ C ↔ d ∣ y-n := by
  obtain ⟨k,hk⟩ := hg
  have hc := displacement_identity A B C n y hr
  constructor
  · intro h
    obtain ⟨l,hl⟩ := h
    apply cancel_unit d B (y-n) u v hu
    refine ⟨l-k*n,?_⟩
    rw [hk,hl] at hc
    linarith only [hc, show d*(l-k*n)=d*l-d*k*n by ring]
  · intro h
    obtain ⟨l,hl⟩ := h
    refine ⟨k*n+B*l,?_⟩
    rw [hc,hk,hl]
    ring

/-- Exact signed defect, with factorization retained as an explicit premise. -/
theorem reduced_displacement (A B C n y d D p : ℤ)
    (hr : B*y=A*n+C) (hg : B-A=d*D) (hc : C=d*p) :
    B*(y-n)=d*(p-D*n) := by
  have h := displacement_identity A B C n y hr
  rw [hg,hc] at h
  linarith only [h, show d*(p-D*n)=d*p-d*D*n by ring]

end CollatzFormal.GeneralG130

#print axioms CollatzFormal.GeneralG130.cancel_unit
#print axioms CollatzFormal.GeneralG130.displacement_identity
#print axioms CollatzFormal.GeneralG130.cancellation_displacement_iff
#print axioms CollatzFormal.GeneralG130.reduced_displacement
