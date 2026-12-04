import CollatzFormal.GeneralG97ExactIntegerTrace

namespace CollatzFormal.GeneralG100
open CollatzFormal.GeneralG96 CollatzFormal.GeneralG97

/-- Retain the exact intermediate lift when composing coarse histories. -/
def Guarded (b : ℤ) (u v : List ℕ) (x z : ℤ) : Prop :=
  ∃ y : ℤ, SafeTrace b u x y ∧ SafeTrace b v y z

theorem guarded_exact (b : ℤ) (u v : List ℕ) (x z : ℤ) :
    Guarded b u v x z ↔ SafeTrace b (u++v) x z := by
  exact (safe_append b u v x z).symm

theorem guarded_assoc (b : ℤ) (u v w : List ℕ) (x z : ℤ) :
    (∃ y, Guarded b u v x y ∧ SafeTrace b w y z) ↔
    (∃ y, SafeTrace b u x y ∧ Guarded b v w y z) := by
  constructor
  · rintro ⟨y,⟨m,hm,hmy⟩,hy⟩
    exact ⟨m,hm,⟨y,hmy,hy⟩⟩
  · rintro ⟨m,hm,⟨y,hmy,hy⟩⟩
    exact ⟨y,⟨m,hm,hmy⟩,hy⟩

/-- Exact precision consumption at a prescribed valuation word. -/
theorem precision_consumption (w : List ℕ) (x x' y y' j : ℤ) (m : ℕ)
    (hx : Trace w x y) (hx' : Trace w x' y')
    (hin : x'-x = (2:ℤ)^(w.sum+m)*j) :
    y'-y = (3:ℤ)^w.length*(2:ℤ)^m*j := by
  have h1 := trace_affine w x y hx
  have h2 := trace_affine w x' y' hx'
  unfold CollatzFormal.GeneralG96.Rel at h1 h2
  rw [word_num,word_den] at h1 h2
  have hdiff : (2:ℤ)^w.sum*(y'-y) = (3:ℤ)^w.length*(x'-x) := by
    calc
      _ = (2:ℤ)^w.sum*y'-(2:ℤ)^w.sum*y := by ring
      _ = _ := by rw [h1,h2] <;> ring
  rw [hin,pow_add] at hdiff
  have he : (2:ℤ)^w.sum*(y'-y-(3:ℤ)^w.length*(2:ℤ)^m*j)=0 := by
    calc
      _ = (2:ℤ)^w.sum*(y'-y)-(3:ℤ)^w.length*((2:ℤ)^w.sum*(2:ℤ)^m*j) := by ring
      _ = 0 := by rw [hdiff] <;> ring
  have hp : (2:ℤ)^w.sum ≠ 0 := by positivity
  have hz := (mul_eq_zero.mp he).resolve_left hp
  omega

/-- A fixed output residue cannot in general be propagated from the same input precision. -/
theorem coarse_split_example :
    (121:ℤ)%8=209%8 ∧ (91:ℤ)%8 ≠ 157%8 ∧
    CollatzFormal.GeneralG96.Rel (stepBlock 2) 121 91 ∧
    CollatzFormal.GeneralG96.Rel (stepBlock 2) 209 157 := by
  norm_num [CollatzFormal.GeneralG96.Rel,stepBlock]

end CollatzFormal.GeneralG100

#print axioms CollatzFormal.GeneralG100.guarded_exact
#print axioms CollatzFormal.GeneralG100.guarded_assoc
#print axioms CollatzFormal.GeneralG100.precision_consumption
#print axioms CollatzFormal.GeneralG100.coarse_split_example
