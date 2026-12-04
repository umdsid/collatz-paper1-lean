import CollatzFormal.GeneralG96ArithmeticBlockSemigroup

namespace CollatzFormal.GeneralG97
open CollatzFormal.GeneralG96

/-- Odd endpoint enforces the exact 2-adic valuation, not only divisibility. -/
def ExactStep (a : ℕ) (x y : ℤ) : Prop :=
  0 < a ∧ Odd x ∧ Odd y ∧ CollatzFormal.GeneralG96.Rel (stepBlock a) x y

/-- Validity retains all integer boundary states; no spurious rational orbit. -/
def Trace : List ℕ → ℤ → ℤ → Prop
  | [], x, y => x=y
  | a::w, x, z => ∃ y : ℤ, ExactStep a x y ∧ Trace w y z

theorem trace_append (u v : List ℕ) (x z : ℤ) :
    Trace (u++v) x z ↔ ∃ y : ℤ, Trace u x y ∧ Trace v y z := by
  induction u generalizing x with
  | nil =>
    simp only [List.nil_append,Trace]
    constructor
    · intro h
      exact ⟨x,rfl,h⟩
    · rintro ⟨y,rfl,h⟩
      exact h
  | cons a u ih =>
    simp only [List.cons_append,Trace]
    constructor
    · rintro ⟨m,hm,h⟩
      obtain ⟨y,hy,hz⟩ := (ih m).mp h
      exact ⟨y,⟨m,hm,hy⟩,hz⟩
    · rintro ⟨y,⟨m,hm,hy⟩,hz⟩
      exact ⟨m,hm,(ih m).mpr ⟨y,hy,hz⟩⟩

theorem trace_affine (w : List ℕ) (x y : ℤ) (h : Trace w x y) : CollatzFormal.GeneralG96.Rel (wordBlock w) x y := by
  induction w generalizing x with
  | nil =>
    change x=y at h
    subst y
    simp [wordBlock,unitBlock,CollatzFormal.GeneralG96.Rel]
  | cons a w ih =>
    obtain ⟨m,hm,ht⟩ := h
    exact rel_comp _ _ _ _ _ hm.2.2.2 (ih m ht)

theorem trace_unique_endpoint (w : List ℕ) (x y z : ℤ)
    (hy : Trace w x y) (hz : Trace w x z) : y=z := by
  have h1 := trace_affine w x y hy
  have h2 := trace_affine w x z hz
  unfold CollatzFormal.GeneralG96.Rel at h1 h2
  have hpos : 0 < (wordBlock w).den := by rw [word_den]; positivity
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := mul_lt_mul_of_pos_left hlt hpos
    linarith only [h,h1,h2]
  · have h := mul_lt_mul_of_pos_left hgt hpos
    linarith only [h,h1,h2]

/-- Exact threshold validity at every microscopic step, including the start. -/
def SafeTrace (b : ℤ) : List ℕ → ℤ → ℤ → Prop
  | [], x, y => x=y ∧ b≤x
  | a::w, x, z => b≤x ∧ ∃ y : ℤ, ExactStep a x y ∧ SafeTrace b w y z

theorem safe_append (b : ℤ) (u v : List ℕ) (x z : ℤ) :
    SafeTrace b (u++v) x z ↔ ∃ y : ℤ, SafeTrace b u x y ∧ SafeTrace b v y z := by
  induction u generalizing x with
  | nil =>
    simp only [List.nil_append,SafeTrace]
    constructor
    · intro h
      have hx : b≤x := by
        cases v with
        | nil => exact h.2
        | cons a v => exact h.1
      exact ⟨x,⟨rfl,hx⟩,h⟩
    · rintro ⟨y,⟨rfl,_⟩,h⟩
      exact h
  | cons a u ih =>
    simp only [List.cons_append,SafeTrace]
    constructor
    · rintro ⟨hx,m,hm,h⟩
      obtain ⟨y,hy,hz⟩ := (ih m).mp h
      exact ⟨y,⟨hx,m,hm,hy⟩,hz⟩
    · rintro ⟨y,⟨hx,m,hm,hy⟩,hz⟩
      exact ⟨hx,m,hm,(ih m).mpr ⟨y,hy,hz⟩⟩

theorem safe_trace (b : ℤ) (w : List ℕ) (x y : ℤ) (h : SafeTrace b w x y) : Trace w x y := by
  induction w generalizing x with
  | nil => exact h.1
  | cons a w ih =>
    obtain ⟨_,m,hm,ht⟩ := h
    exact ⟨m,hm,ih m ht⟩

end CollatzFormal.GeneralG97

#print axioms CollatzFormal.GeneralG97.trace_append
#print axioms CollatzFormal.GeneralG97.trace_affine
#print axioms CollatzFormal.GeneralG97.trace_unique_endpoint
#print axioms CollatzFormal.GeneralG97.safe_append
#print axioms CollatzFormal.GeneralG97.safe_trace
