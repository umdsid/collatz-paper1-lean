import CollatzFormal.GeneralG106Susceptibility

namespace CollatzFormal.GeneralG112
open CollatzFormal.GeneralG105 CollatzFormal.GeneralG106
variable {ι : Type*}

noncomputable def rawTwo (S : Finset ι) (b O : ι → ℝ) (t : ℝ) : ℝ :=
  mean S b O (fun i => O i * O i) t
noncomputable def rawThree (S : Finset ι) (b O : ι → ℝ) (t : ℝ) : ℝ :=
  mean S b O (fun i => (O i * O i) * O i) t
noncomputable def rawFour (S : Finset ι) (b O : ι → ℝ) (t : ℝ) : ℝ :=
  mean S b O (fun i => ((O i * O i) * O i) * O i) t
noncomputable def cumulantThree (S : Finset ι) (b O : ι → ℝ) (t : ℝ) : ℝ :=
  rawThree S b O t - 3 * mean S b O O t * rawTwo S b O t + 2 * (mean S b O O t)^3
noncomputable def cumulantFour (S : Finset ι) (b O : ι → ℝ) (t : ℝ) : ℝ :=
  rawFour S b O t - 4 * mean S b O O t * rawThree S b O t -
    3 * (rawTwo S b O t)^2 + 12 * (mean S b O O t)^2 * rawTwo S b O t -
    6 * (mean S b O O t)^4

theorem raw_two_response (S : Finset ι) (b O : ι → ℝ) (t : ℝ) (hS : S.Nonempty) :
    HasDerivAt (rawTwo S b O)
      (rawThree S b O t - rawTwo S b O t * mean S b O O t) t := by
  exact fluctuation_response S b O (fun i => O i * O i) t hS

theorem raw_three_response (S : Finset ι) (b O : ι → ℝ) (t : ℝ) (hS : S.Nonempty) :
    HasDerivAt (rawThree S b O)
      (rawFour S b O t - rawThree S b O t * mean S b O O t) t := by
  exact fluctuation_response S b O (fun i => (O i * O i)*O i) t hS

theorem third_response (S : Finset ι) (b O : ι → ℝ) (t : ℝ) (hS : S.Nonempty) :
    HasDerivAt (variance S b O O) (cumulantThree S b O t) t := by
  have hd := susceptibility S b O t hS
  have h := (raw_two_response S b O t hS).sub (hd.mul hd)
  have hf : variance S b O O =
      (fun x => rawTwo S b O x - mean S b O O x * mean S b O O x) := rfl
  rw [hf]
  -- HasDerivAt.mul uses the two usual product-rule summands.
  convert h using 1 <;> simp only [cumulantThree, variance, covariance, rawTwo] <;> ring

theorem third_centered (S : Finset ι) (b O : ι → ℝ) (t : ℝ) (hS : S.Nonempty) :
    cumulantThree S b O t =
      mean S b O (fun i => (O i-mean S b O O t)^3) t := by
  let m := mean S b O O t
  have he : (fun i => (O i-m)^3) =
      (fun i => (O i*O i)*O i + ((-3*m)*(O i*O i) + (3*m^2*O i + (-m^3)*1))) := by
    funext i
    ring
  change cumulantThree S b O t = mean S b O (fun i => (O i-m)^3) t
  rw [he]
  simp only [mean_add, mean_scale, mean_one S b O t hS]
  unfold cumulantThree rawThree rawTwo
  dsimp [m]
  ring

theorem fourth_response (S : Finset ι) (b O : ι → ℝ) (t : ℝ) (hS : S.Nonempty) :
    HasDerivAt (cumulantThree S b O) (cumulantFour S b O t) t := by
  have hm := susceptibility S b O t hS
  have h2 := raw_two_response S b O t hS
  have h3 := raw_three_response S b O t hS
  have h := (h3.sub ((hm.const_mul 3).mul h2)).add ((hm.pow 3).const_mul 2)
  have hv : variance S b O O t =
      rawTwo S b O t - mean S b O O t * mean S b O O t := rfl
  have hs : cumulantFour S b O t =
      rawFour S b O t - rawThree S b O t * mean S b O O t -
        (3 * variance S b O O t * rawTwo S b O t +
          3 * mean S b O O t * (rawThree S b O t - rawTwo S b O t * mean S b O O t)) +
        2 * (((3 : ℕ) : ℝ) * mean S b O O t ^ (3 - 1 : ℕ) * variance S b O O t) := by
    rw [hv]
    unfold cumulantFour
    norm_num <;> ring
  rw [hs]
  exact h

end CollatzFormal.GeneralG112

#print axioms CollatzFormal.GeneralG112.raw_two_response
#print axioms CollatzFormal.GeneralG112.raw_three_response
#print axioms CollatzFormal.GeneralG112.third_response
#print axioms CollatzFormal.GeneralG112.third_centered
#print axioms CollatzFormal.GeneralG112.fourth_response
