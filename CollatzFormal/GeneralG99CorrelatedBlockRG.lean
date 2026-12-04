import CollatzFormal.GeneralG96ArithmeticBlockSemigroup

open scoped BigOperators
namespace CollatzFormal.GeneralG99
open CollatzFormal.GeneralG96

/-- Push forward a finite joint block law. The index may encode correlated pairs
or tuples; there is no multiplication of marginal probabilities. -/
noncomputable def pushMass {ι α : Type*} (S : Finset ι) (weight : ι → ℝ)
    (f : ι → α) (a : α) : ℝ := by
  classical
  exact ∑ i ∈ S, if f i = a then weight i else 0

theorem push_nonneg {ι α : Type*} (S : Finset ι) (weight : ι → ℝ) (f : ι → α) (a : α)
    (hw : ∀ i ∈ S, 0≤weight i) : 0≤pushMass S weight f a := by
  classical
  unfold pushMass
  apply Finset.sum_nonneg
  intro i hi
  split_ifs <;> simp [hw i hi]

theorem push_assoc {ι : Type*} (S : Finset ι) (weight : ι → ℝ)
    (u v w : ι → Block) (a : Block) :
    pushMass S weight (fun i => compose (compose (u i) (v i)) (w i)) a =
    pushMass S weight (fun i => compose (u i) (compose (v i) (w i))) a := by
  have hfun : (fun i : ι => compose (compose (u i) (v i)) (w i)) =
      (fun i : ι => compose (u i) (compose (v i) (w i))) := by
    funext i
    exact compose_assoc (u i) (v i) (w i)
  exact congrArg (fun f : ι → Block => pushMass S weight f a) hfun

/-- Two equally weighted two-atom couplings with identical marginals. -/
def diag (b : Bool) : Bool × Bool := (b,b)
def anti (b : Bool) : Bool × Bool := (b,!b)
def massBool (f : Bool → Bool) (b : Bool) : ℚ :=
  ((if f false = b then 1 else 0)+(if f true = b then 1 else 0))/2

theorem same_marginals :
    (∀ b : Bool, massBool (fun i => (diag i).1) b = massBool (fun i => (anti i).1) b) ∧
    (∀ b : Bool, massBool (fun i => (diag i).2) b = massBool (fun i => (anti i).2) b) := by
  constructor <;> intro b <;> cases b <;> norm_num [massBool, diag, anti]

theorem different_combined_laws :
    massBool (fun i => (diag i).1 == (diag i).2) true = 1 ∧
    massBool (fun i => (anti i).1 == (anti i).2) true = 0 := by
  norm_num [massBool, diag, anti]

/-- Denominator of the rational periodic fixed point C/(B-A), in lowest terms.
Defined on the nonsingular examples below; no claim that a rational fixed point is an integer orbit. -/
def reducedDen (u : Block) : ℕ := (u.num-u.den).natAbs / Nat.gcd (u.num-u.den).natAbs u.add.natAbs

def u0 : List ℕ := [1,1,2]
def u1 : List ℕ := [1,2,1]

theorem denominator_nonclosure :
    u0.length=u1.length ∧ u0.sum=u1.sum ∧
    reducedDen (wordBlock u0)=11 ∧ reducedDen (wordBlock u1)=11 ∧
    reducedDen (wordBlock (u0++u0))=11 ∧ reducedDen (wordBlock (u1++u0))=473 ∧
    reducedDen (wordBlock (u0++u1))=473 ∧ reducedDen (wordBlock (u1++u1))=11 := by
  decide

/-- Verify the multiplicative survivor condition on every prefix of the examples. -/
def prefixCheck (w : List ℕ) : Bool :=
  (List.range (w.length+1)).all (fun j => decide ((2:ℕ)^(w.take j).sum ≤ 3^j))

theorem counterexample_survivors :
    prefixCheck u0 = true ∧ prefixCheck u1 = true ∧
    prefixCheck (u0++u0) = true ∧ prefixCheck (u0++u1) = true ∧
    prefixCheck (u1++u0) = true ∧ prefixCheck (u1++u1) = true := by
  decide

end CollatzFormal.GeneralG99

#print axioms CollatzFormal.GeneralG99.push_nonneg
#print axioms CollatzFormal.GeneralG99.push_assoc
#print axioms CollatzFormal.GeneralG99.same_marginals
#print axioms CollatzFormal.GeneralG99.different_combined_laws
#print axioms CollatzFormal.GeneralG99.denominator_nonclosure
#print axioms CollatzFormal.GeneralG99.counterexample_survivors
