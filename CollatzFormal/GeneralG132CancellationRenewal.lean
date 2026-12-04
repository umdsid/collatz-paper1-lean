import CollatzFormal.GeneralG131CancellationTransport

namespace CollatzFormal.GeneralG132
open GeneralG131

/-- An elementary step has translation one: no nonunit cancellation
factor of a prefix can survive the extension by one step. -/
theorem adjacent_unit (d G C g B u v : ℤ)
    (hu : u*B+v*d=1)
    (hp : Cancels d G C)
    (hn : Cancels d (3*G+B*g) (3*C+B)) : d ∣ (1:ℤ) := by
  have h : Cancels d (3*G+B*g) (3*C+B*1) := by
    simpa only [mul_one] using hn
  exact ((prefix_transport d G C g 1 3 B u v hu hp).mp h).2

/-- A divisor common to two nested cancellation factors divides the
translation of the intervening block. -/
theorem shared_translation (d G C g c a B u v : ℤ)
    (hu : u*B+v*d=1) (hp : Cancels d G C)
    (hn : Cancels d (a*G+B*g) (a*C+B*c)) : d ∣ c :=
  ((prefix_transport d G C g c a B u v hu hp).mp hn).2

/-- Common divisors of a prefix and a suffix also cancel the composite. -/
theorem shared_persists (d G C g c a B u v : ℤ)
    (hu : u*B+v*d=1) (hp : Cancels d G C) (hs : Cancels d g c) :
    Cancels d (a*G+B*g) (a*C+B*c) :=
  (prefix_transport d G C g c a B u v hu hp).mpr hs

end CollatzFormal.GeneralG132

#print axioms CollatzFormal.GeneralG132.adjacent_unit
#print axioms CollatzFormal.GeneralG132.shared_translation
#print axioms CollatzFormal.GeneralG132.shared_persists
