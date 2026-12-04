import CollatzFormal.GeneralG97ExactIntegerTrace

namespace CollatzFormal.GeneralG98
open CollatzFormal.GeneralG96 CollatzFormal.GeneralG97

/-- Exact non-descent from an ordinary positive odd integer, not multiplicative survival. -/
def Exceptional (r n : ℕ) : Prop :=
  1 < n ∧ Odd n ∧ ∃ w : List ℕ, w.length = r ∧ ∃ y : ℤ, SafeTrace (n:ℤ) w (n:ℤ) y

theorem exceptional_antitone (r s n : ℕ) (hrs : r ≤ s) (h : Exceptional s n) : Exceptional r n := by
  obtain ⟨hn,ho,w,hw,y,ht⟩ := h
  have hs : SafeTrace (n:ℤ) (w.take r ++ w.drop r) (n:ℤ) y := by
    rw [List.take_append_drop]
    exact ht
  obtain ⟨m,hm,_⟩ := (safe_append _ _ _ _ _).mp hs
  refine ⟨hn,ho,w.take r,?_,m,hm⟩
  rw [List.length_take,hw,min_eq_left hrs]

/-- A useful finite-volume escape criterion, for any nested exceptional sets. -/
theorem finite_cutoff_escape (P : ℕ → ℕ → Prop)
    (hmono : ∀ r s n, r ≤ s → P s n → P r n)
    (hpoint : ∀ n, ∃ r, ¬ P r n) (M : ℕ) :
    ∃ R, ∀ r ≥ R, ∀ n ≤ M, ¬ P r n := by
  induction M with
  | zero =>
    obtain ⟨R,hR⟩ := hpoint 0
    refine ⟨R,?_⟩
    intro r hr n hn h
    have he : n = 0 := by omega
    subst n
    exact hR (hmono R r 0 hr h)
  | succ M ih =>
    obtain ⟨R,hR⟩ := ih
    obtain ⟨S,hS⟩ := hpoint (M+1)
    refine ⟨max R S,?_⟩
    intro r hr n hn hp
    by_cases hle : n ≤ M
    · exact hR r ((le_max_left _ _).trans hr) n hle hp
    · have he : n = M+1 := by omega
      subst n
      exact hS (hmono S r (M+1) ((le_max_right _ _).trans hr) hp)

/-- Exact equivalence: pointwise escape iff all finite integer windows clear.
The difficult direction is establishing pointwise escape, not this equivalence. -/
theorem escape_equiv : (∀ n, ∃ r, ¬ Exceptional r n) ↔
    (∀ M, ∃ R, ∀ r ≥ R, ∀ n ≤ M, ¬ Exceptional r n) := by
  constructor
  · intro h M
    exact finite_cutoff_escape Exceptional exceptional_antitone h M
  · intro h n
    obtain ⟨R,hR⟩ := h n
    exact ⟨R,hR R le_rfl n le_rfl⟩

/-- Exact affine bound for every surviving word with net contraction. -/
theorem surviving_word_bound (w : List ℕ) (n y : ℤ) (ht : SafeTrace n w n y) :
    ((wordBlock w).den-(wordBlock w).num)*n ≤ (wordBlock w).add := by
  have hlast : ∀ (v : List ℕ) (x : ℤ), SafeTrace n v x y → n ≤ y := by
    intro v
    induction v with
    | nil =>
      intro x h
      obtain ⟨hxy,hx⟩ := h
      rwa [← hxy]
    | cons a v ih =>
      intro x h
      obtain ⟨_,m,_,hm⟩ := h
      exact ih m hm
  apply contracting_nondesc_bound _ _ _
  · rw [word_den]; positivity
  · exact trace_affine w n y (safe_trace n w n y ht)
  · exact hlast w n ht

end CollatzFormal.GeneralG98

#print axioms CollatzFormal.GeneralG98.exceptional_antitone
#print axioms CollatzFormal.GeneralG98.finite_cutoff_escape
#print axioms CollatzFormal.GeneralG98.escape_equiv
#print axioms CollatzFormal.GeneralG98.surviving_word_bound
