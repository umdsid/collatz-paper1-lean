import CollatzFormal.GeneralG59NormalizedCancellation
import CollatzFormal.GeneralG60ActualValuationTail

open scoped BigOperators
namespace CollatzFormal.GeneralG61
open CollatzFormal.GeneralG43 CollatzFormal.GeneralG44 CollatzFormal.GeneralG47
open CollatzFormal.GeneralG57 CollatzFormal.GeneralG59 CollatzFormal.GeneralG25

noncomputable def goodWords (r K : ℕ) (b : ℝ) : Finset (List ℕ) := by
  classical
  exact (fixedWords r K).filter (fun w => Real.log (CollatzFormal.GeneralG21.cancellation w:ℝ) < b)

theorem goodWords_card_partition (r K : ℕ) (b : ℝ) :
    (goodWords r K b).card+(gcdTail r K b).card=(fixedWords r K).card := by
  classical
  have hd : Disjoint (goodWords r K b) (gcdTail r K b) := by
    apply Finset.disjoint_left.mpr
    intro w hw hg
    exact (not_lt_of_ge (Finset.mem_filter.mp hg).2) (Finset.mem_filter.mp hw).2
  have hu : goodWords r K b ∪ gcdTail r K b = fixedWords r K := by
    ext w
    simp only [goodWords,gcdTail,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hw
      rcases lt_or_ge (Real.log (CollatzFormal.GeneralG21.cancellation w:ℝ)) b with h | h
      · exact Or.inl ⟨hw,h⟩
      · exact Or.inr ⟨hw,h⟩
  rw [← Finset.card_union_of_disjoint hd,hu]

theorem actual_good_fraction (r d : ℕ) (hd : 0 < d) (b : ℝ) :
    ((fixedWords (r+1) (r+1+d)).card:ℝ)*(1-cancellationError (r+1) (r+1+d) b) ≤
      ((goodWords (r+1) (r+1+d) b).card:ℝ) := by
  have h := normalized_actual_tail r d hd b
  have he : ((goodWords (r+1) (r+1+d) b).card:ℝ)+((gcdTail (r+1) (r+1+d) b).card:ℝ) =
      ((fixedWords (r+1) (r+1+d)).card:ℝ) := by exact_mod_cast goodWords_card_partition (r+1) (r+1+d) b
  nlinarith only [h,he]

theorem actual_positive_sector_good_lower (r K : ℕ) (hK : 0 < K) (beta t b : ℝ) (ht : 0 ≤ t) :
    ((goodWords r K b).card:ℝ)*Real.exp (-beta*(K:ℝ)*Real.log 2+t*(Real.log (fixedGap r K:ℝ)-b)) ≤
      sectorPartition r K beta t := by
  let E := Real.exp (-beta*(K:ℝ)*Real.log 2+t*(Real.log (fixedGap r K:ℝ)-b))
  unfold sectorPartition
  calc
    _ = ∑ _w ∈ goodWords r K b, E := by simp [E,nsmul_eq_mul]
    _ ≤ ∑ w ∈ goodWords r K b, Real.exp (-beta*(K:ℝ)*Real.log 2+t*Real.log (CollatzFormal.GeneralG29.denominator w:ℝ)) := by
      apply Finset.sum_le_sum
      intro w hw
      have hm := Finset.mem_filter.mp hw
      rw [actual_log_denominator r K hK w hm.1]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hm.2.le ht
      nlinarith only [h]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun w _ _ => Real.exp_nonneg _)

/-- Genuine positive-source sector lower bound, with its only remaining
condition the explicit smallness of the cancellation error. -/
theorem actual_positive_sector_half_lower (r d : ℕ) (hd : 0 < d) (beta t b : ℝ) (ht : 0 ≤ t)
    (herr : cancellationError (r+1) (r+1+d) b ≤ 1/2) :
    Real.exp (((r+1:ℕ):ℝ)*entropy (CollatzFormal.GeneralG43.slope (r+1) (r+1+d))) /
      (2*((r+1+d+1:ℕ):ℝ)*CollatzFormal.GeneralG43.slope (r+1) (r+1+d))*
      Real.exp (-beta*((r+1+d:ℕ):ℝ)*Real.log 2+t*(Real.log (fixedGap (r+1) (r+1+d):ℝ)-b)) ≤
      sectorPartition (r+1) (r+1+d) beta t := by
  let R := r+1
  let K := R+d
  let N : ℝ := (fixedWords R K).card
  let s := CollatzFormal.GeneralG43.slope R K
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hs : 0 < s := by dsimp [s,CollatzFormal.GeneralG43.slope,R,K]; positivity
  have hK : 0 < ((K+1:ℕ):ℝ) := by positivity
  have hE := actual_composition_exp_upper r d hd
  change Real.exp ((R:ℝ)*entropy s) ≤ N*((K+1:ℕ):ℝ)*s at hE
  have hdiv : Real.exp ((R:ℝ)*entropy s)/(2*((K+1:ℕ):ℝ)*s) ≤ N/2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*((K+1:ℕ):ℝ)*s)).2
    calc
      _ ≤ N*((K+1:ℕ):ℝ)*s := hE
      _ = _ := by ring
  have hgood := actual_good_fraction r d hd b
  change N*(1-cancellationError R K b) ≤ ((goodWords R K b).card:ℝ) at hgood
  have hhalf : N/2 ≤ N*(1-cancellationError R K b) := by
    have h := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ 1-cancellationError R K b by linarith only [herr]) hN
    linarith only [h]
  exact (mul_le_mul_of_nonneg_right (hdiv.trans (hhalf.trans hgood)) (Real.exp_nonneg _)).trans
    (actual_positive_sector_good_lower R K (by dsimp [R,K]; omega) beta t b ht)

end CollatzFormal.GeneralG61

#print axioms CollatzFormal.GeneralG61.goodWords_card_partition
#print axioms CollatzFormal.GeneralG61.actual_good_fraction
#print axioms CollatzFormal.GeneralG61.actual_positive_sector_good_lower
#print axioms CollatzFormal.GeneralG61.actual_positive_sector_half_lower
