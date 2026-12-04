import CollatzFormal.GeneralG130DisplacementCancellation

namespace CollatzFormal.GeneralG131

def Cancels (d G C : ℤ) : Prop := d ∣ G ∧ d ∣ C

/-- For a fixed unit multiplier b, cancellation of x is preserved exactly
when the affine sum cancels, provided the other summand cancels. -/
theorem transport_component (d a b x y u v : ℤ)
    (hu : u*b+v*d=1) (hx : d ∣ x) :
    d ∣ a*x+b*y ↔ d ∣ y := by
  obtain ⟨k,hk⟩ := hx
  constructor
  · intro h
    obtain ⟨l,hl⟩ := h
    apply GeneralG130.cancel_unit d b y u v hu
    refine ⟨l-a*k,?_⟩
    rw [hk] at hl
    linarith only [hl, show d*(l-a*k)=d*l-a*(d*k) by ring]
  · intro h
    obtain ⟨l,hl⟩ := h
    refine ⟨a*k+b*l,?_⟩
    rw [hk,hl]
    ring

/-- Signed gap and translation obey the same linear composition rule. -/
theorem gap_composition (A B a b : ℤ) :
    B*b-A*a=a*(B-A)+B*(b-a) := by ring

theorem prefix_transport (d G C g c a B u v : ℤ)
    (hu : u*B+v*d=1) (hp : Cancels d G C) :
    Cancels d (a*G+B*g) (a*C+B*c) ↔ Cancels d g c := by
  unfold Cancels at *
  exact and_congr (transport_component d a B G g u v hu hp.1)
    (transport_component d a B C c u v hu hp.2)

theorem suffix_transport (d G C g c a B u v : ℤ)
    (hu : u*a+v*d=1) (hs : Cancels d g c) :
    Cancels d (a*G+B*g) (a*C+B*c) ↔ Cancels d G C := by
  have h := prefix_transport d g c G C B a u v hu hs
  simpa only [add_comm] using h

end CollatzFormal.GeneralG131

#print axioms CollatzFormal.GeneralG131.transport_component
#print axioms CollatzFormal.GeneralG131.gap_composition
#print axioms CollatzFormal.GeneralG131.prefix_transport
#print axioms CollatzFormal.GeneralG131.suffix_transport
