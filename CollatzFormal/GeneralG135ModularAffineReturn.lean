import CollatzFormal.GeneralG131CancellationTransport

namespace CollatzFormal.GeneralG135

variable {R : Type*} [CommRing R]

/-- Cancellation by a specified unit, also valid over composite moduli. -/
theorem unit_left_cancel (b u x y : R) (hu : u*b=1)
    (h : b*x=b*y) : x=y := by
  calc
    x = u*(b*x) := by rw [← mul_assoc,hu,one_mul]
    _ = u*(b*y) := by rw [h]
    _ = y := by rw [← mul_assoc,hu,one_mul]

/-- Composition of normalized affine states, with explicit inverse data. -/
theorem normalized_update (A B C a b c U V L M : R)
    (hU : U*B=1) (hV : V*b=1) (hL : L=U*A) (hM : M=U*C) :
    (U*V)*(a*A)= (V*a)*L ∧
    (U*V)*(a*C+B*c)=(V*a)*M+V*c := by
  rw [hL,hM]
  constructor
  · ring
  · calc
      (U*V)*(a*C+B*c) = (V*a)*(U*C)+V*c*(U*B) := by ring
      _ = _ := by rw [hU,mul_one]

/-- Equality of two cumulative affine states is exactly an identity interval.
All inverse premises are automatic for normalized Collatz states modulo m
when m is coprime to six. -/
theorem affine_return_iff (a b c L M L' M' u v : R)
    (hu : u*b=1) (hv : v*L=1)
    (hL : b*L'=a*L) (hM : b*M'=a*M+c) :
    (L'=L ∧ M'=M) ↔ (b=a ∧ c=0) := by
  constructor
  · rintro ⟨h1,h2⟩
    have he : L*b=L*a := by
      rw [h1] at hL
      simpa only [mul_comm] using hL
    have hab := unit_left_cancel L v b a hv he
    have hc : c=0 := by
      rw [h2,hab] at hM
      linear_combination -hM
    exact ⟨hab,hc⟩
  · rintro ⟨hab,hc⟩
    constructor
    · apply unit_left_cancel b u L' L hu
      calc
        b*L'=a*L := hL
        _=b*L := by rw [hab]
    · apply unit_left_cancel b u M' M hu
      calc
        b*M'=a*M+c := hM
        _=b*M := by rw [hab,hc,add_zero]

end CollatzFormal.GeneralG135

#print axioms CollatzFormal.GeneralG135.unit_left_cancel
#print axioms CollatzFormal.GeneralG135.normalized_update
#print axioms CollatzFormal.GeneralG135.affine_return_iff
