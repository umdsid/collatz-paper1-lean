import Mathlib

namespace CollatzFormal.GeneralG20

/-- A finite injective record map bounds the number of words by the
size of its record space. -/
theorem record_card_bound {α γ : Type*} (W : Finset α) (R : Finset γ)
    (record : α → γ) (hm : ∀ w ∈ W, record w ∈ R)
    (hi : Set.InjOn record (↑W : Set α)) : W.card ≤ R.card := by
  classical
  exact Finset.card_le_card_of_injOn record hm hi

/-- A finite sum of bounded bucket counts pays only the number of buckets. -/
theorem bucket_sum_bound {α : Type*} (I : Finset α) (N : α → ℝ) (B : ℝ)
    (h : ∀ i ∈ I, N i ≤ B) :
    ∑ i ∈ I, N i ≤ (I.card : ℝ)*B := by
  calc
    ∑ i ∈ I, N i ≤ ∑ _i ∈ I, B := Finset.sum_le_sum h
    _ = (I.card : ℝ)*B := by simp

/-- Entropy bounds on each record bucket imply an exponential total bound. -/
theorem exponential_bucket_bound {α : Type*} (I : Finset α) (N : α → ℝ)
    (r s c T : ℝ) (h : ∀ i ∈ I, N i ≤ Real.exp (r*s-c*T)) :
    ∑ i ∈ I, N i ≤ (I.card : ℝ)*Real.exp (r*s-c*T) := by
  exact bucket_sum_bound I N _ h

end CollatzFormal.GeneralG20

#print axioms CollatzFormal.GeneralG20.record_card_bound
#print axioms CollatzFormal.GeneralG20.bucket_sum_bound
#print axioms CollatzFormal.GeneralG20.exponential_bucket_bound
