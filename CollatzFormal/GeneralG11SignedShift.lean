import CollatzFormal.GeneralG10SignedGuards

namespace CollatzFormal.GeneralG11
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG10

def Cylinder (w : List ℕ) (n : ℤ) : Prop :=
  n % 2 = 1 ∧ ∃ x : ℤ, x % 2 = 1 ∧ Guarded w n x

/-- Integer shift by an even multiple preserves parity. -/
theorem odd_shift (n t : ℤ) (k : ℕ) (hn : n % 2 = 1) :
    (n + (2:ℤ)^(k+1)*t) % 2 = 1 := by
  have h : (2:ℤ)^(k+1)*t = 2*((2:ℤ)^k*t) := by rw [pow_succ]; ring
  rw [h]
  omega

/-- Shift every intermediate point consistently with the affine word. -/
theorem guarded_shift (w : List ℕ) (n x t : ℤ) (hg : Guarded w n x) :
    Guarded w (n+(2:ℤ)^(valuationTotal w+1)*t)
      (x+2*(3:ℤ)^w.length*t) := by
  induction w generalizing n x t with
  | nil =>
    change x = n at hg
    subst x
    simp [Guarded, valuationTotal]
  | cons a w ih =>
    change 0 < a ∧ ∃ m : ℤ, m % 2 = 1 ∧ 3*n+1 = (2:ℤ)^a*m ∧ Guarded w m x at hg
    obtain ⟨ha,m,hm,he,hrest⟩ := hg
    change 0 < a ∧ ∃ m' : ℤ, m' % 2 = 1 ∧
      3*(n+(2:ℤ)^(valuationTotal (a::w)+1)*t)+1 = (2:ℤ)^a*m' ∧
      Guarded w m' (x+2*(3:ℤ)^(a::w).length*t)
    refine ⟨ha,m+(2:ℤ)^(valuationTotal w+1)*(3*t),odd_shift m (3*t) _ hm,?_,?_⟩
    · have hpow : (2:ℤ)^(valuationTotal (a::w)+1) = (2:ℤ)^a*(2:ℤ)^(valuationTotal w+1) := by
        rw [valuationTotal, Nat.add_assoc, pow_add]
      rw [hpow]
      calc
        _ = (3*n+1)+3*((2:ℤ)^a*(2:ℤ)^(valuationTotal w+1)*t) := by ring
        _ = _ := by rw [he]; ring
    · have hh := ih m x (3*t) hrest
      convert hh using 1 <;> simp [pow_succ] <;> ring

theorem cylinder_shift (w : List ℕ) (n t : ℤ) (hn : Cylinder w n) :
    Cylinder w (n+(2:ℤ)^(valuationTotal w+1)*t) := by
  obtain ⟨hn,x,hx,hg⟩ := hn
  refine ⟨odd_shift n t _ hn,x+2*(3:ℤ)^w.length*t,?_,guarded_shift w n x t hg⟩
  have h : 2*(3:ℤ)^w.length*t = 2*((3:ℤ)^w.length*t) := by ring
  rw [h]
  omega

/-- An explicit inverse of a power of two modulo three. -/
theorem two_power_square_mod_three (k : ℕ) :
    ∃ z : ℤ, (2:ℤ)^k*(2:ℤ)^k = 1+3*z := by
  induction k with
  | zero => exact ⟨0,by norm_num⟩
  | succ k ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨1+4*z,?_⟩
    calc
      (2:ℤ)^(k+1)*(2:ℤ)^(k+1) = 4*((2:ℤ)^k*(2:ℤ)^k) := by rw [pow_succ]; ring
      _ = _ := by rw [hz]; ring

theorem step_start_odd (a : ℕ) (n m : ℤ) (ha : 0 < a)
    (he : 3*n+1 = (2:ℤ)^a*m) : n % 2 = 1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
  have h : (2:ℤ)^(k+1)*m = 2*((2:ℤ)^k*m) := by rw [pow_succ]; ring
  rw [h] at he
  omega

end CollatzFormal.GeneralG11

#print axioms CollatzFormal.GeneralG11.odd_shift
#print axioms CollatzFormal.GeneralG11.guarded_shift
#print axioms CollatzFormal.GeneralG11.cylinder_shift
#print axioms CollatzFormal.GeneralG11.two_power_square_mod_three
#print axioms CollatzFormal.GeneralG11.step_start_odd
