import CollatzFormal.GeneralG53CompositionCount

open scoped BigOperators
namespace CollatzFormal.GeneralG56
open CollatzFormal.GeneralG44 CollatzFormal.GeneralG53

/-- Unnormalized binomial weights for the parameter r/(r+d).
Integer arithmetic avoids division or logarithms at the boundary. -/
def binWeight (r d j : ℕ) : ℕ := (r+d).choose j * r^j * d^(r+d-j)

theorem binWeight_adjacent (r d j : ℕ) (hj : j<r+d) :
    binWeight r d (j+1)*((j+1)*d)=binWeight r d j*((r+d-j)*r) := by
  have he : r+d-j=r+d-(j+1)+1 := by omega
  have hchoose := Nat.choose_succ_right_eq (r+d) j
  unfold binWeight
  calc
    _ = ((r+d).choose (j+1)*(j+1))*(r^j*r)*(d^(r+d-(j+1))*d) := by rw [pow_succ r j]; ring
    _ = ((r+d).choose j*(r+d-j))*(r^j*r)*(d^(r+d-(j+1))*d) := by rw [hchoose]
    _ = _ := by rw [he,pow_succ d (r+d-(j+1))]; ring

theorem binWeight_increase (r d j : ℕ) (hd : 0<d) (hj : j<r) :
    binWeight r d j≤binWeight r d (j+1) := by
  have hcoeff : (j+1)*d≤(r+d-j)*r := by
    have h := Nat.mul_le_mul (show j+1≤r by omega) (show d≤r+d-j by omega)
    calc
      _ ≤ r*(r+d-j) := h
      _ = _ := Nat.mul_comm _ _
  have h := Nat.mul_le_mul_left (binWeight r d j) hcoeff
  rw [← binWeight_adjacent r d j (by omega)] at h
  by_contra hn
  have hh := Nat.mul_lt_mul_of_pos_right (lt_of_not_ge hn) (show 0<(j+1)*d by positivity)
  omega

theorem binWeight_decrease (r d j : ℕ) (hd : 0<d) (hj : r≤j) (hK : j<r+d) :
    binWeight r d (j+1)≤binWeight r d j := by
  have hcoeff : (r+d-j)*r≤(j+1)*d := by
    have h := Nat.mul_le_mul (show r+d-j≤d by omega) (show r≤j+1 by omega)
    calc
      _ ≤ d*(j+1) := h
      _ = _ := Nat.mul_comm _ _
  have h := Nat.mul_le_mul_left (binWeight r d j) hcoeff
  rw [← binWeight_adjacent r d j hK] at h
  by_contra hn
  have hh := Nat.mul_lt_mul_of_pos_right (lt_of_not_ge hn) (show 0<(j+1)*d by positivity)
  omega

theorem binWeight_mode (r d j : ℕ) (hd : 0<d) (hj : j≤r+d) :
    binWeight r d j≤binWeight r d r := by
  by_cases h : j≤r
  · have hbelow : ∀ l j : ℕ, j+l=r → binWeight r d j≤binWeight r d r := by
      intro l
      induction l with
      | zero =>
        intro j he
        have hj' : j=r := by omega
        exact le_of_eq (congrArg (binWeight r d) hj')
      | succ l ih =>
        intro j he
        exact (binWeight_increase r d j hd (by omega)).trans (ih (j+1) (by omega))
    exact hbelow (r-j) j (by omega)
  · have habove : ∀ i : ℕ, r+i≤r+d → binWeight r d (r+i)≤binWeight r d r := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro he
        have hstep := binWeight_decrease r d (r+i) hd (by omega) (by omega)
        exact hstep.trans (ih (by omega))
    have he : r+(j-r)=j := by omega
    simpa only [he] using habove (j-r) (by omega)

theorem binWeight_sum (r d : ℕ) :
    ∑ j ∈ Finset.range (r+d+1), binWeight r d j=(r+d)^(r+d) := by
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro j _
  unfold binWeight
  change (r+d).choose j * r^j * d^(r+d-j) =
    r^j * d^(r+d-j) * (r+d).choose j
  ac_rfl

theorem binomial_mode_lower (r d : ℕ) (hd : 0<d) :
    (r+d)^(r+d)≤(r+d+1)*binWeight r d r := by
  rw [← binWeight_sum]
  calc
    _ ≤ ∑ _j ∈ Finset.range (r+d+1), binWeight r d r := by
      apply Finset.sum_le_sum
      intro j hj
      exact binWeight_mode r d j hd (by have h := Finset.mem_range.mp hj; omega)
    _ = _ := by simp [nsmul_eq_mul]

/-- Uniform lower bound for the actual fixed-total compositions, before
logarithms. Taking logs gives the ordinary polynomial entropy prefactor. -/
theorem actual_composition_lower_integer (r d : ℕ) (hd : 0<d) :
    (r+1)*(r+1+d)^(r+1+d) ≤
      (r+1+d+1)*(r+1+d)*(fixedWords (r+1) (r+1+d)).card*(r+1)^(r+1)*d^d := by
  let R := r+1
  let K := R+d
  have hc : K.choose R*R=K*(fixedWords R K).card := by
    change (r+1+d).choose (r+1)*(r+1)=(r+1+d)*(fixedWords (r+1) (r+1+d)).card
    rw [fixedWords_card_choose]
    have h := (Nat.add_one_mul_choose_eq (r+d) r).symm
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
  have h := Nat.mul_le_mul_left R (binomial_mode_lower R d hd)
  change R*K^K ≤ R*((K+1)*binWeight R d R) at h
  have he : binWeight R d R=K.choose R*R^R*d^d := by
    unfold binWeight
    simp [K]
  rw [he] at h
  change R*K^K ≤ (K+1)*K*(fixedWords R K).card*R^R*d^d
  calc
    _ ≤ R*((K+1)*(K.choose R*R^R*d^d)) := h
    _ = (K+1)*(K.choose R*R)*R^R*d^d := by ring
    _ = _ := by rw [hc]; ring

end CollatzFormal.GeneralG56

#print axioms CollatzFormal.GeneralG56.binWeight_adjacent
#print axioms CollatzFormal.GeneralG56.binWeight_increase
#print axioms CollatzFormal.GeneralG56.binWeight_decrease
#print axioms CollatzFormal.GeneralG56.binWeight_mode
#print axioms CollatzFormal.GeneralG56.binWeight_sum
#print axioms CollatzFormal.GeneralG56.binomial_mode_lower
#print axioms CollatzFormal.GeneralG56.actual_composition_lower_integer
