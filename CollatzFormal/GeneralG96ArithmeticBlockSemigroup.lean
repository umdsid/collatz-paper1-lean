import Mathlib

namespace CollatzFormal.GeneralG96

/-- An exact affine block. No rounding, quotient or probabilistic closure. -/
structure Block where
  num : ℤ
  den : ℤ
  add : ℤ
  deriving DecidableEq, Repr

def unitBlock : Block := ⟨1,1,0⟩

def compose (u v : Block) : Block :=
  ⟨v.num*u.num, v.den*u.den, v.num*u.add+u.den*v.add⟩

def stepBlock (a : ℕ) : Block := ⟨3,(2:ℤ)^a,1⟩

def wordBlock : List ℕ → Block
  | [] => unitBlock
  | a::w => compose (stepBlock a) (wordBlock w)

def Rel (u : Block) (x y : ℤ) : Prop := u.den*y = u.num*x+u.add

theorem compose_assoc (u v w : Block) : compose (compose u v) w = compose u (compose v w) := by
  cases u; cases v; cases w
  simp only [compose, Block.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

theorem compose_unit_left (u : Block) : compose unitBlock u = u := by
  cases u
  simp [compose,unitBlock]

theorem compose_unit_right (u : Block) : compose u unitBlock = u := by
  cases u
  simp [compose,unitBlock]

theorem word_append (u v : List ℕ) : wordBlock (u++v) = compose (wordBlock u) (wordBlock v) := by
  induction u with
  | nil => simpa only [List.nil_append,wordBlock,compose_unit_left]
  | cons a u ih =>
    simp only [List.cons_append,wordBlock,ih,compose_assoc]

theorem word_num (w : List ℕ) : (wordBlock w).num = (3:ℤ)^w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [wordBlock,compose,stepBlock,ih,List.length_cons,pow_succ]

theorem word_den (w : List ℕ) : (wordBlock w).den = (2:ℤ)^w.sum := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [wordBlock,compose,stepBlock,ih,List.sum_cons,pow_add]
    ring

theorem rel_comp (u v : Block) (x y z : ℤ) (hu : Rel u x y) (hv : Rel v y z) :
    Rel (compose u v) x z := by
  unfold Rel at hu hv ⊢
  change (v.den*u.den)*z = (v.num*u.num)*x+(v.num*u.add+u.den*v.add)
  calc
    _ = u.den*(v.den*z) := by ring
    _ = u.den*(v.num*y+v.add) := by rw [hv]
    _ = v.num*(u.den*y)+u.den*v.add := by ring
    _ = _ := by rw [hu]; ring

/-- Non-descent of a contracting block requires an explicit finite upper bound. -/
theorem contracting_nondesc_bound (u : Block) (x y : ℤ) (hd : 0 ≤ u.den)
    (h : Rel u x y) (hxy : x ≤ y) : (u.den-u.num)*x ≤ u.add := by
  unfold Rel at h
  have h' := mul_le_mul_of_nonneg_left hxy hd
  nlinarith only [h,h']

end CollatzFormal.GeneralG96

#print axioms CollatzFormal.GeneralG96.compose_assoc
#print axioms CollatzFormal.GeneralG96.compose_unit_left
#print axioms CollatzFormal.GeneralG96.compose_unit_right
#print axioms CollatzFormal.GeneralG96.word_append
#print axioms CollatzFormal.GeneralG96.word_num
#print axioms CollatzFormal.GeneralG96.word_den
#print axioms CollatzFormal.GeneralG96.rel_comp
#print axioms CollatzFormal.GeneralG96.contracting_nondesc_bound
