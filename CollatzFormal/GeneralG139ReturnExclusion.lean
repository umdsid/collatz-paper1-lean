import CollatzFormal.GeneralG130DisplacementCancellation
import CollatzFormal.GeneralG121LinearPacking

namespace CollatzFormal.GeneralG139

/-- A cancellation divisor cannot exceed a strictly positive translation. -/
theorem translation_limit (d C : ℕ) (hd : d ∣ C) (hC : 0 < C) :
    d ≤ C := Nat.le_of_dvd hC hd

theorem no_short_return (d C : ℕ) (hC : 0 < C) (hsmall : C < d) :
    ¬ d ∣ C := by
  intro hd
  exact (not_le_of_gt hsmall) (translation_limit d C hd hC)

/-- With a uniform lower bound on the gap between successive return times,
the number of visits to one state is limited. The separation premise
must be established on the actual interval family. -/
theorem return_visit_bound (t : ℕ → ℝ) (L W : ℝ) (m : ℕ)
    (hL : 0 < L) (hW : t m-t 0 ≤ W)
    (hsep : ∀ i < m, L ≤ t (i+1)-t i) :
    (m : ℝ)+1 ≤ 1+W/L := by
  have h := GeneralG121.linear_count t L 1 W m hL zero_lt_one hW
    (fun i hi => by simpa only [one_mul] using hsep i hi)
  simpa only [one_mul] using h

/-- Prime-power nesting requires only the divisibility of the moduli. -/
theorem nested_cancellation (d e G C : ℤ) (hde : d ∣ e)
    (hG : e ∣ G) (hC : e ∣ C) : d ∣ G ∧ d ∣ C :=
  ⟨dvd_trans hde hG,dvd_trans hde hC⟩

end CollatzFormal.GeneralG139

#print axioms CollatzFormal.GeneralG139.translation_limit
#print axioms CollatzFormal.GeneralG139.no_short_return
#print axioms CollatzFormal.GeneralG139.return_visit_bound
#print axioms CollatzFormal.GeneralG139.nested_cancellation
