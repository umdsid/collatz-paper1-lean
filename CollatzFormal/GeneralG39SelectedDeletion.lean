import CollatzFormal.GeneralG22PrefixWalk
import CollatzFormal.GeneralG23ActualRecords

namespace CollatzFormal.GeneralG39
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG13 CollatzFormal.GeneralG14 CollatzFormal.GeneralG21 CollatzFormal.GeneralG22

/-- Select a crossing using the actual integer translation, not a supplied cost sequence. -/
theorem select_translation_crossing (w : List ℕ) (d : ℕ) (hd : 0 < d)
    (hc : d ≤ translation w) :
    ∃ z : List ℕ, ∃ a : ℕ, ∃ s : List ℕ,
      w = z ++ a::s ∧ translation s < d ∧ d ≤ translation (a::s) := by
  induction w with
  | nil => simp [translation] at hc; omega
  | cons a w ih =>
    by_cases h : translation w < d
    · exact ⟨[],a,w,rfl,h,hc⟩
    · obtain ⟨z,b,s,he,hlo,hhi⟩ := ih (le_of_not_gt h)
      exact ⟨a::z,b,s,by rw [he]; rfl,hlo,hhi⟩

theorem translation_pos_of_nonempty (w : List ℕ) (hw : w ≠ []) : 0 < translation w := by
  cases w with
  | nil => exact False.elim (hw rfl)
  | cons a s =>
    simp only [translation]
    have h : 0 < (3:ℕ)^s.length := by positivity
    omega

theorem rotated_gap (u v : List ℕ) : signedGap (u++v) = signedGap (v++u) := by
  simp only [signedGap, List.length_append, valuationTotal_append]
  rw [Nat.add_comm u.length v.length, Nat.add_comm (valuationTotal u) (valuationTotal v)]

/-- Every positive word satisfying the actual two divisibility constraints admits a
centered rotation and an actual translation-crossing record. No record-existence
hypothesis or modular inverse witness is supplied by the caller. -/
theorem actual_selected_record (w : List ℕ) (d : ℕ) (hd : 0 < d)
    (hw : w ≠ []) (hp : ∀ a ∈ w, 0 < a)
    (hg : d ∣ (signedGap w).natAbs) (hc : d ∣ translation w) :
    ∃ u v z : List ℕ, ∃ a : ℕ, ∃ s : List ℕ,
      w = u++v ∧ v++u = z++a::s ∧
      (∀ j ≤ w.length, centered (v++u) j ≤ 0) ∧
      translation s < d ∧ d ≤ translation (a::s) ∧
      d ∣ (signedGap (v++u)).natAbs ∧ d ∣ translation (v++u) := by
  obtain ⟨u,v,hs,hm⟩ := actual_nonpositive_rotation w
  have hpos : ∀ a ∈ u++v, 0 < a := by rw [← hs]; exact hp
  have hcancel : cancellation w = cancellation (v++u) := by
    rw [hs]; exact rotate_append_cancellation u v hpos
  have hdiv : d ∣ cancellation w := Nat.dvd_gcd hc hg
  rw [hcancel] at hdiv
  have hc' : d ∣ translation (v++u) := dvd_trans hdiv (Nat.gcd_dvd_left _ _)
  have hg' : d ∣ (signedGap (v++u)).natAbs := dvd_trans hdiv (Nat.gcd_dvd_right _ _)
  have hne : v++u ≠ [] := by
    intro he
    have hlen := congrArg List.length he
    simp only [List.length_append,List.length_nil] at hlen
    apply hw
    apply List.length_eq_zero_iff.mp
    rw [hs,List.length_append]
    omega
  obtain ⟨z,a,s,hcut,hlo,hhi⟩ := select_translation_crossing (v++u) d hd
    (Nat.le_of_dvd (translation_pos_of_nonempty _ hne) hc')
  exact ⟨u,v,z,a,s,hs,hcut,hm,hlo,hhi,hg',hc'⟩

end CollatzFormal.GeneralG39

#print axioms CollatzFormal.GeneralG39.select_translation_crossing
#print axioms CollatzFormal.GeneralG39.translation_pos_of_nonempty
#print axioms CollatzFormal.GeneralG39.rotated_gap
#print axioms CollatzFormal.GeneralG39.actual_selected_record
