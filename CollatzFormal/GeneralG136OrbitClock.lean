import CollatzFormal.GeneralG135ModularAffineReturn

namespace CollatzFormal.GeneralG136
variable {R : Type*} [CommRing R]

/-- Replacing the affine intercept by the observed orbit position at a fixed
initial integer preserves the equality relation of the joint state. -/
theorem clock_position_iff (L M L' M' n y y' : R)
    (hy : y=L*n+M) (hy' : y'=L'*n+M') :
    (L'=L ∧ y'=y) ↔ (L'=L ∧ M'=M) := by
  constructor
  · rintro ⟨hL,h⟩
    refine ⟨hL,?_⟩
    rw [hL] at hy'
    linear_combination hy-hy'+h
  · rintro ⟨hL,hM⟩
    exact ⟨hL,by rw [hy',hy,hL,hM]⟩

theorem clock_return_iff (a b c L M L' M' n y y' u v : R)
    (hu : u*b=1) (hv : v*L=1)
    (hL : b*L'=a*L) (hM : b*M'=a*M+c)
    (hy : y=L*n+M) (hy' : y'=L'*n+M') :
    (L'=L ∧ y'=y) ↔ (b=a ∧ c=0) :=
  (clock_position_iff L M L' M' n y y' hy hy').trans
    (GeneralG135.affine_return_iff a b c L M L' M' u v hu hv hL hM)

/-- The joint state transition along an exact affine block. -/
theorem orbit_update (a b c L M L' M' n y y' : R)
    (hL : b*L'=a*L) (hM : b*M'=a*M+c)
    (hy : y=L*n+M) (hy' : y'=L'*n+M') :
    b*y'=a*y+c := by
  rw [hy,hy']
  calc
    b*(L'*n+M')=(b*L')*n+b*M' := by ring
    _=(a*L)*n+(a*M+c) := by rw [hL,hM]
    _=_ := by ring

end CollatzFormal.GeneralG136

#print axioms CollatzFormal.GeneralG136.clock_position_iff
#print axioms CollatzFormal.GeneralG136.clock_return_iff
#print axioms CollatzFormal.GeneralG136.orbit_update
