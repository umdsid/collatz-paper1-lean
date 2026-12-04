import CollatzFormal.GeneralG43ConcreteDivisorCount
import CollatzFormal.GeneralG29ActualDenominator

open scoped BigOperators
namespace CollatzFormal.GeneralG44
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG13 CollatzFormal.GeneralG21
open CollatzFormal.GeneralG29 CollatzFormal.GeneralG43 CollatzFormal.GeneralG25

noncomputable def fixedWords (r K : ℕ) : Finset (List ℕ) := divisorWords r K 1

def fixedGap (r K : ℕ) : ℕ := ((3:ℤ)^r-(2:ℤ)^K).natAbs

noncomputable def gcdBucket (r K d : ℕ) : Finset (List ℕ) :=
  (fixedWords r K).filter (fun w => cancellation w=d)

noncomputable def gcdTail (r K : ℕ) (b : ℝ) : Finset (List ℕ) := by
  classical
  exact (fixedWords r K).filter (fun w => b ≤ Real.log (cancellation w:ℝ))

noncomputable def prefactor (r K : ℕ) : ℝ :=
  (r:ℝ)*(((r+1:ℕ):ℝ)^2*((K+1:ℕ):ℝ)^2)

theorem fixedWords_mem (r K : ℕ) (w : List ℕ) :
    w ∈ fixedWords r K ↔ w.length=r ∧ valuationTotal w=K ∧ (∀ a ∈ w, 0<a) := by
  simp [fixedWords, divisorWords_mem]

theorem fixed_gap_eq (r K : ℕ) (w : List ℕ) (hw : w ∈ fixedWords r K) :
    gap w=fixedGap r K := by
  obtain ⟨hl,ht,_⟩ := (fixedWords_mem r K w).mp hw
  unfold gap signedGap fixedGap
  rw [hl,ht]

theorem fixed_gap_pos (r K : ℕ) (hK : 0<K) : 0<fixedGap r K := by
  by_contra h
  have hz : ((3:ℤ)^r-(2:ℤ)^K).natAbs=0 := by
    unfold fixedGap at h; omega
  have he : (3:ℤ)^r-(2:ℤ)^K=0 := by simpa using hz
  have hd : (2:ℤ) ∣ (3:ℤ)^r-(2:ℤ)^K := by rw [he]; exact dvd_zero _
  obtain ⟨i,j,hh⟩ := gap_two_unit r K 2 hK hd
  omega

theorem cancellation_divisor (r K : ℕ) (hK : 0<K) (w : List ℕ)
    (hw : w ∈ fixedWords r K) : cancellation w ∈ (fixedGap r K).divisors := by
  apply Nat.mem_divisors.mpr
  refine ⟨?_,(fixed_gap_pos r K hK).ne'⟩
  rw [← fixed_gap_eq r K w hw]
  exact Nat.gcd_dvd_right _ _

theorem gcdBucket_subset (r K d : ℕ) : gcdBucket r K d ⊆ divisorWords r K d := by
  intro w hw
  obtain ⟨hf,hc⟩ := Finset.mem_filter.mp hw
  obtain ⟨hl,ht,hp⟩ := (fixedWords_mem r K w).mp hf
  apply (divisorWords_mem r K d w).mpr
  refine ⟨hl,ht,hp,?_,?_⟩
  · rw [← hc]; exact Nat.gcd_dvd_right _ _
  · rw [← hc]; exact Nat.gcd_dvd_left _ _

theorem actual_bucket_bound (r K d : ℕ) (hr : 0<r) (hK : r<K) (hd : 0<d) :
    ((gcdBucket r K d).card:ℝ) ≤ prefactor r K *
      Real.exp ((r:ℝ)*entropy (slope r K)-deletionCoeff (slope r K)*Real.log (d:ℝ)) := by
  have h : ((gcdBucket r K d).card:ℝ) ≤ ((divisorWords r K d).card:ℝ) := by
    exact_mod_cast Finset.card_le_card (gcdBucket_subset r K d)
  exact h.trans (actual_per_divisor_polynomial r K d hr hK hd)

theorem actual_denominator_rotation (v w : List ℕ) (hp : ∀ a ∈ v++w, 0<a) :
    denominator (v++w)=denominator (w++v) := by
  have he : gap (v++w)=gap (w++v) := by
    unfold gap signedGap
    simp only [List.length_append,valuationTotal_append]
    rw [Nat.add_comm v.length w.length, Nat.add_comm (valuationTotal v) (valuationTotal w)]
  unfold denominator
  rw [he,rotate_append_cancellation v w hp]

end CollatzFormal.GeneralG44

#print axioms CollatzFormal.GeneralG44.fixedWords_mem
#print axioms CollatzFormal.GeneralG44.fixed_gap_eq
#print axioms CollatzFormal.GeneralG44.fixed_gap_pos
#print axioms CollatzFormal.GeneralG44.cancellation_divisor
#print axioms CollatzFormal.GeneralG44.gcdBucket_subset
#print axioms CollatzFormal.GeneralG44.actual_bucket_bound
#print axioms CollatzFormal.GeneralG44.actual_denominator_rotation
