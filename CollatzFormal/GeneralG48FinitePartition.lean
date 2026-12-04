import CollatzFormal.GeneralG47ActualSectorWeight
import CollatzFormal.GeneralG24WordBox

open scoped BigOperators
namespace CollatzFormal.GeneralG48
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG21 CollatzFormal.GeneralG24
open CollatzFormal.GeneralG29

noncomputable def boxPartition (M r : ℕ) (q t : ℝ) : ℝ :=
  ∑ w ∈ wordBox M r, q^(valuationTotal w)*Real.exp (t*Real.log (denominator w:ℝ))

theorem boxPartition_zero (M r : ℕ) (q : ℝ) :
    boxPartition M r q 0=(∑ a ∈ Finset.range M, q^(a+1))^r := by
  simpa [boxPartition] using wordBox_geometric_partition M r q

theorem attractive_box_upper (M r : ℕ) (hr : 0<r) (q u : ℝ) (hq : 0≤q)
    (hq1 : q<1) (hu : 0≤u) : boxPartition M r q (-u) ≤ (q/(1-q))^r := by
  unfold boxPartition
  calc
    _ ≤ ∑ w ∈ wordBox M r, q^(valuationTotal w) := by
      apply Finset.sum_le_sum
      intro w hw
      obtain ⟨hl,hpos⟩ := (wordBox_mem M r w).mp hw
      have hK : 0<valuationTotal w := by
        have h := positive_total_ge_length w (fun a ha => (hpos a ha).1)
        omega
      have hQ : 1≤(denominator w:ℝ) := by exact_mod_cast denominator_pos w hK
      have hlog := Real.log_nonneg hQ
      have he : Real.exp (-u*Real.log (denominator w:ℝ)) ≤ 1 := by
        rw [← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) hlog
      simpa using mul_le_mul_of_nonneg_left he (pow_nonneg hq (valuationTotal w))
    _ = _ := wordBox_geometric_partition M r q
    _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg (fun a _ => pow_nonneg hq _))
      (finite_geometric_upper M q hq hq1) r

theorem box_ground_lower (M r : ℕ) (hM : 0<M) (q t : ℝ) (hq : 0≤q) :
    q^(r+1) ≤ boxPartition M (r+1) q t := by
  let w := List.replicate (r+1) 1
  have hw : w ∈ wordBox M (r+1) := by
    apply (wordBox_mem M (r+1) w).mpr
    refine ⟨by simp [w],?_⟩
    intro a ha
    have he : a=1 := by simpa [w] using ha
    subst a
    omega
  have he : valuationTotal w=r+1 := CollatzFormal.GeneralG09.all_one_total _
  have hQ : denominator w=1 := denominator_all_one r
  have h := Finset.single_le_sum (s := wordBox M (r+1))
    (f := fun v => q^(valuationTotal v)*Real.exp (t*Real.log (denominator v:ℝ)))
    (fun v _ => mul_nonneg (pow_nonneg hq _) (Real.exp_nonneg _)) hw
  rw [he,hQ] at h
  simpa [boxPartition] using h

end CollatzFormal.GeneralG48

#print axioms CollatzFormal.GeneralG48.boxPartition_zero
#print axioms CollatzFormal.GeneralG48.attractive_box_upper
#print axioms CollatzFormal.GeneralG48.box_ground_lower
