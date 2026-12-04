import CollatzFormal.GeneralG56CompositionLower
import CollatzFormal.GeneralG25EntropyTangent

namespace CollatzFormal.GeneralG57
open CollatzFormal.GeneralG43 CollatzFormal.GeneralG44 CollatzFormal.GeneralG25
open CollatzFormal.GeneralG56

theorem entropy_scale_identity (R D : ℝ) (hR : 0 < R) (hD : 0 < D) :
    R * entropy ((R+D)/R) = (R+D)*Real.log (R+D)-R*Real.log R-D*Real.log D := by
  have hRD : 0 < R+D := by positivity
  have he : (R+D)/R-1 = D/R := by field_simp [hR.ne'] <;> ring
  unfold entropy
  rw [he, Real.log_div hRD.ne' hR.ne', Real.log_div hD.ne' hR.ne']
  field_simp [hR.ne'] <;> ring

theorem fixedWords_card_pos_interior (r d : ℕ) (hd : 0 < d) :
    0 < (fixedWords (r+1) (r+1+d)).card := by
  have h := actual_composition_lower_integer r d hd
  by_contra hn
  have hz : (fixedWords (r+1) (r+1+d)).card = 0 := by omega
  rw [hz] at h
  simp only [Nat.mul_zero,Nat.zero_mul] at h
  have hp : 0 < (r+1)*(r+1+d)^(r+1+d) := by positivity
  omega

/-- Actual G56 integer lower bound, in logarithmic form, including the
polynomial finite-size loss. No entropy approximation is assumed. -/
theorem actual_log_composition_lower (r d : ℕ) (hd : 0 < d) :
    ((r+1:ℕ):ℝ)*entropy (slope (r+1) (r+1+d)) -
      Real.log ((r+1+d+1:ℕ):ℝ) - Real.log (slope (r+1) (r+1+d)) ≤
      Real.log ((fixedWords (r+1) (r+1+d)).card:ℝ) := by
  let R : ℝ := (r+1:ℕ)
  let D : ℝ := d
  let K : ℝ := (r+1+d:ℕ)
  let N : ℝ := (fixedWords (r+1) (r+1+d)).card
  have hR : 0 < R := by dsimp [R]; positivity
  have hD : 0 < D := by dsimp [D]; exact_mod_cast hd
  have hK : 0 < K := by dsimp [K]; positivity
  have hN : 0 < N := by dsimp [N]; exact_mod_cast fixedWords_card_pos_interior r d hd
  have hKD : K=R+D := by simp [K,R,D]
  have hi : R*K^(r+1+d) ≤ (K+1)*K*N*R^(r+1)*D^d := by
    dsimp [R,K,N,D]
    exact_mod_cast actual_composition_lower_integer r d hd
  have hl := Real.log_le_log (mul_pos hR (pow_pos hK _)) hi
  rw [Real.log_mul hR.ne' (pow_ne_zero _ hK.ne'), Real.log_pow,
    Real.log_mul (by positivity : (K+1)*K*N*R^(r+1) ≠ 0) (pow_ne_zero _ hD.ne'),
    Real.log_mul (by positivity : (K+1)*K*N ≠ 0) (pow_ne_zero _ hR.ne'),
    Real.log_mul (by positivity : (K+1)*K ≠ 0) hN.ne',
    Real.log_mul (by positivity : K+1 ≠ 0) hK.ne', Real.log_pow, Real.log_pow] at hl
  change Real.log R + K*Real.log K ≤ Real.log (K+1)+Real.log K+Real.log N+R*Real.log R+D*Real.log D at hl
  have he := entropy_scale_identity R D hR hD
  rw [← hKD] at he
  have hs : slope (r+1) (r+1+d)=K/R := by rfl
  have hkp : ((r+1+d+1:ℕ):ℝ)=K+1 := by simp [K]
  rw [hs,hkp,Real.log_div hK.ne' hR.ne']
  change R*entropy (K/R)-Real.log (K+1)-(Real.log K-Real.log R) ≤ Real.log N
  linarith only [hl,he]

theorem actual_composition_log_bracket (r d : ℕ) (hd : 0 < d) :
    ((r+1:ℕ):ℝ)*entropy (slope (r+1) (r+1+d)) -
      Real.log ((r+1+d+1:ℕ):ℝ) - Real.log (slope (r+1) (r+1+d)) ≤
      Real.log ((fixedWords (r+1) (r+1+d)).card:ℝ) ∧
    Real.log ((fixedWords (r+1) (r+1+d)).card:ℝ) ≤
      ((r+1:ℕ):ℝ)*entropy (slope (r+1) (r+1+d)) := by
  refine ⟨actual_log_composition_lower r d hd, ?_⟩
  have hR : 0 < ((r+1:ℕ):ℝ) := by positivity
  have hD : 0 < (d:ℝ) := by exact_mod_cast hd
  have hk : 1 < slope (r+1) (r+1+d) := by
    unfold CollatzFormal.GeneralG43.slope
    apply (lt_div_iff₀ hR).2
    push_cast
    linarith
  have hrel : ((r+1+d:ℕ):ℝ)=((r+1:ℕ):ℝ)*slope (r+1) (r+1+d) := by
    unfold CollatzFormal.GeneralG43.slope
    field_simp [hR.ne'] <;> ring
  exact unrestricted_entropy_upper _ _ _ _ (by omega) hk hrel
    (fixedWords_card_pos_interior r d hd) (fun w hw => (fixedWords_mem _ _ w).mp hw)

end CollatzFormal.GeneralG57

#print axioms CollatzFormal.GeneralG57.entropy_scale_identity
#print axioms CollatzFormal.GeneralG57.fixedWords_card_pos_interior
#print axioms CollatzFormal.GeneralG57.actual_log_composition_lower
#print axioms CollatzFormal.GeneralG57.actual_composition_log_bracket
