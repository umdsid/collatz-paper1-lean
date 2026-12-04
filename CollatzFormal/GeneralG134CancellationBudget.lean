import CollatzFormal.GeneralG130DisplacementCancellation
import CollatzFormal.GeneralG129StoppingCount

namespace CollatzFormal.GeneralG134

/-- A nonzero displacement bounds every positive common divisor. -/
theorem displacement_bound (G d D delta : ℕ)
    (hf : d*D=G) (hd : d ∣ delta) (hdelta : 0 < delta) :
    G ≤ D*delta :=
  GeneralG120.bucket_spacing G d D delta D hf hd hdelta le_rfl

/-- Escape energy separates into a gap term and cancellation term. -/
theorem log_cancellation (B G D d : ℝ)
    (hG : 0 < G) (hD : 0 < D) (hd : 0 < d)
    (hf : d*D=G) :
    Real.log B-Real.log D =
      Real.log B-Real.log G+Real.log d := by
  have h : Real.log G=Real.log d+Real.log D := by
    rw [← hf, Real.log_mul hd.ne' hD.ne']
  linarith

/-- A two-ended code with a reconstruction premise. -/
theorem two_ended_code {X D P S : Type*}
    [Fintype X] [Fintype D] [Fintype P] [Fintype S]
    (f : X → D × (P × S)) (hf : Function.Injective f) :
    Fintype.card X ≤ Fintype.card D * (Fintype.card P * Fintype.card S) := by
  simpa only [Fintype.card_prod] using Fintype.card_le_of_injective f hf

end CollatzFormal.GeneralG134

#print axioms CollatzFormal.GeneralG134.displacement_bound
#print axioms CollatzFormal.GeneralG134.log_cancellation
#print axioms CollatzFormal.GeneralG134.two_ended_code
