import CollatzFormal.GeneralG57LogComposition
import CollatzFormal.GeneralG58UniformGapDivisors
import CollatzFormal.GeneralG45ActualDivisorTail

namespace CollatzFormal.GeneralG59
open CollatzFormal.GeneralG43 CollatzFormal.GeneralG44 CollatzFormal.GeneralG25
open CollatzFormal.GeneralG57 CollatzFormal.GeneralG45

noncomputable def cancellationError (r K : ℕ) (b : ℝ) : ℝ :=
  ((fixedGap r K).divisors.card:ℝ)*prefactor r K*((K+1:ℕ):ℝ)*CollatzFormal.GeneralG43.slope r K*
    Real.exp (-deletionCoeff (CollatzFormal.GeneralG43.slope r K)*b)

theorem actual_composition_exp_upper (r d : ℕ) (hd : 0 < d) :
    Real.exp (((r+1:ℕ):ℝ)*entropy (CollatzFormal.GeneralG43.slope (r+1) (r+1+d))) ≤
      ((fixedWords (r+1) (r+1+d)).card:ℝ)*((r+1+d+1:ℕ):ℝ)*CollatzFormal.GeneralG43.slope (r+1) (r+1+d) := by
  have h := actual_log_composition_lower r d hd
  have hn : 0 < ((fixedWords (r+1) (r+1+d)).card:ℝ) := by exact_mod_cast fixedWords_card_pos_interior r d hd
  have hk : 0 < CollatzFormal.GeneralG43.slope (r+1) (r+1+d) := by unfold CollatzFormal.GeneralG43.slope; positivity
  have hK : 0 < ((r+1+d+1:ℕ):ℝ) := by positivity
  have he : ((r+1:ℕ):ℝ)*entropy (CollatzFormal.GeneralG43.slope (r+1) (r+1+d)) ≤
      Real.log ((fixedWords (r+1) (r+1+d)).card:ℝ)+Real.log ((r+1+d+1:ℕ):ℝ)+Real.log (CollatzFormal.GeneralG43.slope (r+1) (r+1+d)) := by linarith only [h]
  have hl := Real.exp_le_exp.mpr he
  rwa [Real.exp_add,Real.exp_add,Real.exp_log hn,Real.exp_log hK,Real.exp_log hk] at hl

/-- The actual exceptional fraction has a finite explicit bound. -/
theorem normalized_actual_tail (r d : ℕ) (hd : 0 < d) (b : ℝ) :
    ((gcdTail (r+1) (r+1+d) b).card:ℝ) ≤
      ((fixedWords (r+1) (r+1+d)).card:ℝ)*cancellationError (r+1) (r+1+d) b := by
  let R := r+1
  let K := R+d
  have h := actual_gcd_tail R K (by dsimp [R]; omega) (by dsimp [K]; omega) b
  have hE := actual_composition_exp_upper r d hd
  change Real.exp ((R:ℝ)*entropy (CollatzFormal.GeneralG43.slope R K)) ≤ ((fixedWords R K).card:ℝ)*((K+1:ℕ):ℝ)*CollatzFormal.GeneralG43.slope R K at hE
  change ((gcdTail R K b).card:ℝ) ≤ ((fixedWords R K).card:ℝ)*cancellationError R K b
  rw [sub_eq_add_neg,Real.exp_add] at h
  have hp : 0 ≤ prefactor R K := by unfold prefactor; positivity
  apply h.trans
  calc
    _ ≤ ((fixedGap R K).divisors.card:ℝ)*prefactor R K*
        ((((fixedWords R K).card:ℝ)*((K+1:ℕ):ℝ)*CollatzFormal.GeneralG43.slope R K)*Real.exp (-(deletionCoeff (CollatzFormal.GeneralG43.slope R K)*b))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hE (Real.exp_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) hp)
    _ = _ := by unfold cancellationError; ring

/-- Uniform polynomial budget: an explicit bound in terms of the depth alone. -/
theorem prefactor_polynomial_bound (r K : ℕ) (hr : 0 < r) (M : ℝ)
    (hM : 1 ≤ M) (hk : (K:ℝ) ≤ M*(r:ℝ)) :
    prefactor r K*((K+1:ℕ):ℝ)*CollatzFormal.GeneralG43.slope r K ≤ (M+1)^4*((r:ℝ)+1)^6 := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hM' : 0 ≤ M := by linarith
  have hs : CollatzFormal.GeneralG43.slope r K ≤ M+1 := by
    unfold CollatzFormal.GeneralG43.slope
    exact ((div_le_iff₀ hr').2 hk).trans (by linarith)
  have hs0 : 0 ≤ CollatzFormal.GeneralG43.slope r K := by unfold CollatzFormal.GeneralG43.slope; positivity
  have hK : ((K+1:ℕ):ℝ) ≤ (M+1)*((r:ℝ)+1) := by
    push_cast
    nlinarith only [hk,hM',hr']
  have hr1 : (r:ℝ) ≤ (r:ℝ)+1 := by linarith
  have h1 : ((r+1:ℕ):ℝ)^2 = ((r:ℝ)+1)^2 := by push_cast <;> rfl
  have h2 : ((K+1:ℕ):ℝ)^3 ≤ ((M+1)*((r:ℝ)+1))^3 :=
    pow_le_pow_left₀ (by positivity) hK 3
  unfold prefactor
  rw [h1]
  calc
    _ = (r:ℝ)*((r:ℝ)+1)^2*(((K+1:ℕ):ℝ)^3)*CollatzFormal.GeneralG43.slope r K := by ring
    _ ≤ ((r:ℝ)+1)*((r:ℝ)+1)^2*(((M+1)*((r:ℝ)+1))^3)*(M+1) := by
      have ha := mul_le_mul_of_nonneg_right hr1 (show 0 ≤ ((r:ℝ)+1)^2 by positivity)
      have hb := mul_le_mul ha h2 (by positivity) (by positivity)
      exact mul_le_mul hb hs hs0 (by positivity)
    _ = _ := by ring

/-- Logarithms can be bounded by any prescribed positive linear CollatzFormal.GeneralG43.slope,
with a source-dependent constant. No asymptotic logarithm lemma needed. -/
theorem log_linear_budget (x a : ℝ) (hx : 0 < x) (ha : 0 < a) :
    Real.log x ≤ a*x-1-Real.log a := by
  have h := Real.log_le_sub_one_of_pos (mul_pos ha hx)
  rw [Real.log_mul ha.ne' hx.ne'] at h
  linarith only [h]

/-- A uniform quantified exponential estimate for the actual exceptional
fraction, conditional only on a positive lower bound for the canonical
coefficient on the chosen CollatzFormal.GeneralG43.slope interval. -/
theorem cancellationError_exponential (M c0 eta : ℝ) (hM : 1 ≤ M)
    (hc0 : 0 < c0) (he : 0 < eta) :
    ∃ N : ℕ, ∀ r K : ℕ, N ≤ r → 0 < r → r < K → (K:ℝ) ≤ M*(r:ℝ) →
      c0 ≤ deletionCoeff (CollatzFormal.GeneralG43.slope r K) →
      cancellationError r K (eta*(r:ℝ)) ≤ Real.exp (-(c0*eta/2)*(r:ℝ)) := by
  let a := c0*eta/48
  have ha : 0 < a := by dsimp [a]; positivity
  let B := 4*Real.log (M+1)+6*(a-1-Real.log a)
  have he' : 0 < c0*eta/4 := by positivity
  obtain ⟨N1,hN1⟩ := CollatzFormal.GeneralG58.fixedGap_divisor_subextensive M (by linarith) (c0*eta/4) he'
  obtain ⟨N2,hN2⟩ := exists_nat_gt (8*B/(c0*eta))
  refine ⟨max N1 N2, ?_⟩
  intro r K hr hr0 hK hk hc
  have hr1 : N1 ≤ r := (le_max_left _ _).trans hr
  have hr2 : N2 ≤ r := (le_max_right _ _).trans hr
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr0
  have hr2' : (N2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr2
  have hd := hN1 r K hr1 (by omega) hk
  have hn : 0 < (fixedGap r K).divisors.card := Finset.card_pos.mpr
    ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,(fixed_gap_pos r K (by omega)).ne'⟩⟩
  have hn' : 0 < ((fixedGap r K).divisors.card:ℝ) := by exact_mod_cast hn
  have hde : ((fixedGap r K).divisors.card:ℝ) ≤ Real.exp ((c0*eta/4)*(r:ℝ)) := by
    rw [← Real.exp_log hn']
    exact Real.exp_le_exp.mpr hd
  have hp := prefactor_polynomial_bound r K hr0 M hM hk
  have hlog := log_linear_budget ((r:ℝ)+1) a (by positivity) ha
  have hB := (div_lt_iff₀ (mul_pos hc0 he)).mp (hN2.trans_le hr2')
  have hpoly : (M+1)^4*((r:ℝ)+1)^6 ≤ Real.exp ((c0*eta/4)*(r:ℝ)) := by
    have hmp : 0 < M+1 := by linarith
    have hrp : 0 < (r:ℝ)+1 := by positivity
    rw [← Real.exp_log (mul_pos (pow_pos hmp 4) (pow_pos hrp 6)),Real.log_mul (pow_ne_zero _ hmp.ne') (pow_ne_zero _ hrp.ne'),Real.log_pow,Real.log_pow]
    apply Real.exp_le_exp.mpr
    dsimp [B] at hB
    dsimp [a] at hB hlog
    norm_num at hB hlog ⊢
    nlinarith only [hB,hlog]
  have hp0 : 0 ≤ prefactor r K*((K+1:ℕ):ℝ)*CollatzFormal.GeneralG43.slope r K := by
    unfold prefactor CollatzFormal.GeneralG43.slope
    positivity
  have hcoef := mul_le_mul_of_nonneg_right hc (mul_nonneg he.le hr'.le)
  have hexp : Real.exp (-deletionCoeff (CollatzFormal.GeneralG43.slope r K)*(eta*(r:ℝ))) ≤ Real.exp (-c0*eta*(r:ℝ)) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [hcoef]
  unfold cancellationError
  calc
    _ = (((fixedGap r K).divisors.card:ℝ)*(prefactor r K*((K+1:ℕ):ℝ)*CollatzFormal.GeneralG43.slope r K))*Real.exp (-deletionCoeff (CollatzFormal.GeneralG43.slope r K)*(eta*(r:ℝ))) := by ring
    _ ≤ (Real.exp ((c0*eta/4)*(r:ℝ))*Real.exp ((c0*eta/4)*(r:ℝ)))*Real.exp (-c0*eta*(r:ℝ)) := by
      exact mul_le_mul (mul_le_mul hde (hp.trans hpoly) hp0 (Real.exp_nonneg _)) hexp (Real.exp_nonneg _) (by positivity)
    _ = _ := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring

noncomputable def interiorCoeff (a M : ℝ) : ℝ :=
  min (Real.log a/growthScale M) ((Real.log M-Real.log (M-1))/Real.log 2)

theorem interiorCoeff_pos (a M : ℝ) (ha : 1 < a) (hM : a ≤ M) :
    0 < interiorCoeff a M := by
  have hm : 1 < M := ha.trans_le hM
  have hMg : 0 < growthScale M := (Real.log_pos (by norm_num : (1:ℝ) < 3)).trans_le (le_max_left _ _)
  have hlog : Real.log (M-1) < Real.log M := Real.log_lt_log (by linarith) (by linarith)
  unfold interiorCoeff
  exact lt_min (div_pos (Real.log_pos ha) hMg) (div_pos (sub_pos.mpr hlog) (Real.log_pos (by norm_num)))

theorem interiorCoeff_le (a M k : ℝ) (ha : 1 < a) (hak : a ≤ k) (hkM : k ≤ M) :
    interiorCoeff a M ≤ deletionCoeff k := by
  have hk : 1 < k := ha.trans_le hak
  have hM : 1 < M := hk.trans_le hkM
  have hkp : 0 < k := by linarith
  have hMp : 0 < M := by linarith
  have hk1 : 0 < k-1 := by linarith
  have hM1 : 0 < M-1 := by linarith
  have hh : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmk : 0 < growthScale k := (Real.log_pos (by norm_num : (1:ℝ) < 3)).trans_le (le_max_left _ _)
  have hmM : 0 < growthScale M := (Real.log_pos (by norm_num : (1:ℝ) < 3)).trans_le (le_max_left _ _)
  have hm : growthScale k ≤ growthScale M := by
    unfold growthScale
    exact max_le_max (le_refl _) (mul_le_mul_of_nonneg_right hkM hh.le)
  have hlog := Real.log_le_log (by linarith : 0 < a) hak
  have hlogk := Real.log_le_log hk1 (show k-1 ≤ k by linarith)
  have hs : Real.log a ≤ entropy k := by
    unfold entropy
    have h := mul_nonneg hk1.le (sub_nonneg.mpr hlogk)
    nlinarith only [hlog,h]
  have hleft : Real.log a/growthScale M ≤ entropy k/growthScale k := by
    apply (div_le_div_iff₀ hmM hmk).2
    exact (mul_le_mul_of_nonneg_left hm (Real.log_nonneg ha.le)).trans (mul_le_mul_of_nonneg_right hs hmM.le)
  have hratio : M/(M-1) ≤ k/(k-1) := by
    apply (div_le_div_iff₀ hM1 hk1).2
    nlinarith only [hkM]
  have hright := Real.log_le_log (div_pos hMp hM1) hratio
  rw [Real.log_div hMp.ne' hM1.ne',Real.log_div hkp.ne' hk1.ne'] at hright
  unfold interiorCoeff deletionCoeff
  exact min_le_min hleft (div_le_div_of_nonneg_right hright hh.le)

/-- Typical cancellation for actual words, uniformly on a compact interior
CollatzFormal.GeneralG43.slope interval. The decay coefficient is explicit, not assumed positive. -/
theorem interior_cancellation_exponential (a M eta : ℝ) (ha : 1 < a) (hM : a ≤ M)
    (he : 0 < eta) :
    ∃ N : ℕ, ∀ r K : ℕ, N ≤ r → 0 < r → r < K →
      a ≤ CollatzFormal.GeneralG43.slope r K → CollatzFormal.GeneralG43.slope r K ≤ M →
      cancellationError r K (eta*(r:ℝ)) ≤ Real.exp (-(interiorCoeff a M*eta/2)*(r:ℝ)) := by
  obtain ⟨N,hN⟩ := cancellationError_exponential M (interiorCoeff a M) eta (by linarith) (interiorCoeff_pos a M ha hM) he
  refine ⟨N, ?_⟩
  intro r K hr hr0 hK hak hkM
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr0
  have hk : (K:ℝ) ≤ M*(r:ℝ) := by
    unfold CollatzFormal.GeneralG43.slope at hkM
    exact (div_le_iff₀ hr').mp hkM
  exact hN r K hr hr0 hK hk (interiorCoeff_le a M (CollatzFormal.GeneralG43.slope r K) ha hak hkM)

end CollatzFormal.GeneralG59

#print axioms CollatzFormal.GeneralG59.actual_composition_exp_upper
#print axioms CollatzFormal.GeneralG59.normalized_actual_tail
#print axioms CollatzFormal.GeneralG59.prefactor_polynomial_bound
#print axioms CollatzFormal.GeneralG59.log_linear_budget
#print axioms CollatzFormal.GeneralG59.cancellationError_exponential
#print axioms CollatzFormal.GeneralG59.interiorCoeff_pos
#print axioms CollatzFormal.GeneralG59.interiorCoeff_le
#print axioms CollatzFormal.GeneralG59.interior_cancellation_exponential
