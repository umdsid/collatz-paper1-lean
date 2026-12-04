import CollatzFormal.GeneralG71AttractiveLowerLimit

open scoped BigOperators
namespace CollatzFormal.GeneralG72
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG21 CollatzFormal.GeneralG25
open CollatzFormal.GeneralG29 CollatzFormal.GeneralG43 CollatzFormal.GeneralG44
open CollatzFormal.GeneralG47 CollatzFormal.GeneralG49 CollatzFormal.GeneralG58
open CollatzFormal.GeneralG59 CollatzFormal.GeneralG65 CollatzFormal.GeneralG67
open CollatzFormal.GeneralG69 CollatzFormal.GeneralG70

theorem slope_scale (r K : ℕ) (hr : 0 < r) :
    (r:ℝ)*growthScale (CollatzFormal.GeneralG43.slope r K)=max ((r:ℝ)*Real.log 3) ((K:ℝ)*Real.log 2) := by
  have hR : 0 < (r:ℝ) := by exact_mod_cast hr
  have hrel : (r:ℝ)*CollatzFormal.GeneralG43.slope r K=(K:ℝ) := by
    unfold CollatzFormal.GeneralG43.slope
    field_simp [hR.ne'] <;> ring
  unfold growthScale
  rcases le_total (Real.log 3) (CollatzFormal.GeneralG43.slope r K*Real.log 2) with hh | hh
  · have h := mul_le_mul_of_nonneg_left hh hR.le
    have he : (r:ℝ)*(CollatzFormal.GeneralG43.slope r K*Real.log 2)=(K:ℝ)*Real.log 2 := by rw [← hrel]; ring
    rw [he] at h
    rw [max_eq_right hh,max_eq_right h,he]
  · have h := mul_le_mul_of_nonneg_left hh hR.le
    have he : (r:ℝ)*(CollatzFormal.GeneralG43.slope r K*Real.log 2)=(K:ℝ)*Real.log 2 := by rw [← hrel]; ring
    rw [he] at h
    rw [max_eq_left hh,max_eq_left h]

theorem attractive_equal_sector_upper (r : ℕ) (beta u : ℝ) (hb : 0 < beta) (hu : 0 ≤ u) :
    sectorPartition (r+1) (r+1) beta (-u) ≤ Real.exp (((r+1:ℕ):ℝ)*attractivePressure beta u) := by
  have hcard : (fixedWords (r+1) (r+1)).card ≤ 1 := equal_length_total_count (r+1) 1
  unfold sectorPartition
  calc
    _ ≤ ∑ _w ∈ fixedWords (r+1) (r+1), Real.exp (-beta*((r+1:ℕ):ℝ)*Real.log 2) := by
      apply Finset.sum_le_sum
      intro w hw
      obtain ⟨hl,ht,hp⟩ := (fixedWords_mem _ _ w).mp hw
      have he := equal_length_total_all_one w hp (ht.trans hl.symm)
      rw [hl] at he
      rw [he,denominator_all_one]
      simp
    _ ≤ Real.exp (-beta*((r+1:ℕ):ℝ)*Real.log 2) := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      have hc : ((fixedWords (r+1) (r+1)).card:ℝ) ≤ 1 := by exact_mod_cast hcard
      simpa using mul_le_mul_of_nonneg_right hc (Real.exp_nonneg (-beta*((r+1:ℕ):ℝ)*Real.log 2))
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left (attractive_ground_le beta u hb hu) (show 0 ≤ ((r+1:ℕ):ℝ) by positivity)
      nlinarith only [h]

/-- Actual fixed-total attractive envelope, with a single explicit error term
valid for all positive beta and nonnegative u. -/
theorem attractive_sector_upper (r K : ℕ) (hr : 0 < r) (hK : r < K)
    (beta u : ℝ) (hb : 0 < beta) (hu : 0 ≤ u) :
    sectorPartition r K beta (-u) ≤ prefactor r K*((fixedGap r K).divisors.card:ℝ)*
      Real.exp ((r:ℝ)*attractivePressure beta u+u*(gapLoss r K+Real.log (r:ℝ))) := by
  let k := CollatzFormal.GeneralG43.slope r K
  let c := deletionCoeff k
  let D := Real.log (fixedGap r K:ℝ)
  let L := gapLoss r K
  let P := attractivePressure beta u
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hr1 : 1 ≤ (r:ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hk : 1 < k := by
    dsimp [k,CollatzFormal.GeneralG43.slope]
    apply (lt_div_iff₀ hr').2
    simpa using (show (r:ℝ) < (K:ℝ) by exact_mod_cast hK)
  have hrel : (K:ℝ)=(r:ℝ)*k := by dsimp [k,CollatzFormal.GeneralG43.slope]; field_simp [hr'.ne'] <;> ring
  have hL : 0 ≤ L := gapLoss_nonnegative r K (by omega)
  have hD : 0 ≤ D := Real.log_nonneg (by exact_mod_cast (show 1 ≤ fixedGap r K by have h := fixed_gap_pos r K (by omega); omega))
  have hlog : 0 ≤ Real.log (r:ℝ) := Real.log_nonneg hr1
  have he : D=(r:ℝ)*growthScale k-L := by
    dsimp [D,L,gapLoss,k]
    rw [slope_scale r K hr]
    ring
  have hC : 0 ≤ c := (deletionCoeff_bounds k hk).1
  have hA : 0 ≤ prefactor r K*((fixedGap r K).divisors.card:ℝ) := by unfold prefactor; positivity
  by_cases hcase : k ≤ 2 ∨ (2:ℝ)/3 ≤ beta
  · have hf := attractive_fluid_le beta u k hb hu hk
    have hg := ordinary_cancellation_rate beta u k hb hu hk hcase
    have hs := actual_sector_envelope r K hr hK beta u
    change sectorPartition r K beta (-u) ≤ Real.exp (-beta*(K:ℝ)*Real.log 2-u*D)*
      (prefactor r K*Real.exp ((r:ℝ)*entropy k)*(((fixedGap r K).divisors.card:ℝ)*Real.exp (max 0 ((u-c)*D)))) at hs
    have hExp : -beta*(K:ℝ)*Real.log 2-u*D+(r:ℝ)*entropy k+max 0 ((u-c)*D) ≤ (r:ℝ)*P+u*(L+Real.log (r:ℝ)) := by
      by_cases huc : u ≤ c
      · have hh : (u-c)*D ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr huc) hD
        rw [max_eq_left hh,he,hrel]
        have hF := mul_le_mul_of_nonneg_left hf hr'.le
        change (r:ℝ)*(entropy k-beta*k*Real.log 2+(-u)*growthScale k) ≤ (r:ℝ)*P at hF
        nlinarith only [hF,mul_nonneg hu hlog]
      · have hcu : c ≤ u := le_of_lt (lt_of_not_ge huc)
        rw [max_eq_right (mul_nonneg (sub_nonneg.mpr hcu) hD),he,hrel]
        have hG := mul_le_mul_of_nonneg_left hg hr'.le
        change (r:ℝ)*(entropy k-c*growthScale k-beta*k*Real.log 2) ≤ (r:ℝ)*P at hG
        nlinarith only [hG,mul_le_mul_of_nonneg_right hcu hL,mul_nonneg hu hlog]
    apply hs.trans
    calc
      _ = prefactor r K*((fixedGap r K).divisors.card:ℝ)*Real.exp (-beta*(K:ℝ)*Real.log 2-u*D+(r:ℝ)*entropy k+max 0 ((u-c)*D)) := by rw [Real.exp_add,Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) hA
  · push_neg at hcase
    have h32 : Real.log 3 ≤ 2*Real.log 2 := by
      have h := Real.log_le_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) ≤ (2:ℝ)^2)
      rw [Real.log_pow] at h
      norm_num at h
      exact h
    have hm : Real.log 3 ≤ k*Real.log 2 := h32.trans (mul_le_mul_of_nonneg_right hcase.1.le (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)))
    have hp := small_beta_weighted_rate beta u hb hu hcase.2
    have hs := actual_high_slope_sector r K hr hK beta u hb hu hm
    have hKD : (K:ℝ)*Real.log 2-D=L := by
      have hL' : L=(r:ℝ)*growthScale k-D := by linarith only [he]
      rw [hL']
      unfold growthScale
      rw [max_eq_right hm,hrel]
      ring
    have hP : ((r+1:ℕ):ℝ)^2*((K+1:ℕ):ℝ)^2 ≤ prefactor r K := by
      unfold prefactor
      have h := mul_le_mul_of_nonneg_right hr1 (show 0 ≤ ((r+1:ℕ):ℝ)^2*((K+1:ℕ):ℝ)^2 by positivity)
      simpa using h
    apply hs.trans
    change (((r+1:ℕ):ℝ)^2*((K+1:ℕ):ℝ)^2)*((fixedGap r K).divisors.card:ℝ)*
      Real.exp ((r:ℝ)*max (-beta*Real.log 2) (Real.log (CollatzFormal.GeneralG64.geom (beta+u)))+u*((K:ℝ)*Real.log 2-D+Real.log (r:ℝ))) ≤ _
    rw [hKD]
    apply mul_le_mul (mul_le_mul_of_nonneg_right hP (by positivity)) _ (Real.exp_nonneg _) hA
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left hp hr'.le]

theorem sector_prefactor_subextensive (M eps : ℝ) (hM : 1 ≤ M) (he : 0 < eps) :
    ∃ N : ℕ, ∀ r K : ℕ, N ≤ r → 0 < r → r < K → (K:ℝ) ≤ M*(r:ℝ) →
      prefactor r K*((fixedGap r K).divisors.card:ℝ) ≤ Real.exp (eps*(r:ℝ)) := by
  let a := eps/24
  have ha : 0 < a := by dsimp [a]; positivity
  let B := 4*Real.log (M+1)+6*(a-1-Real.log a)
  obtain ⟨N1,hN1⟩ := fixedGap_divisor_subextensive M (by linarith) (eps/2) (by positivity)
  obtain ⟨N2,hN2⟩ := exists_nat_gt (4*B/eps)
  refine ⟨max N1 N2,?_⟩
  intro r K hr hr0 hK hk
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr0
  have hN : (N2:ℝ) ≤ (r:ℝ) := by exact_mod_cast ((le_max_right N1 N2).trans hr)
  have hB := (div_lt_iff₀ he).mp (hN2.trans_le hN)
  have hl := log_linear_budget ((r:ℝ)+1) a (by positivity) ha
  have hmp : 0 < M+1 := by linarith
  have hrp : 0 < (r:ℝ)+1 := by positivity
  have hpoly : (M+1)^4*((r:ℝ)+1)^6 ≤ Real.exp (eps/2*(r:ℝ)) := by
    rw [← Real.exp_log (mul_pos (pow_pos hmp 4) (pow_pos hrp 6)),Real.log_mul (pow_ne_zero _ hmp.ne') (pow_ne_zero _ hrp.ne'),Real.log_pow,Real.log_pow]
    apply Real.exp_le_exp.mpr
    dsimp [B,a] at hB hl
    norm_num at hB hl ⊢
    nlinarith only [hB,hl]
  have hp := prefactor_polynomial_bound r K hr0 M hM hk
  have hs : 1 ≤ CollatzFormal.GeneralG43.slope r K := by
    unfold CollatzFormal.GeneralG43.slope
    apply (le_div_iff₀ hr').2
    simpa using (show (r:ℝ) ≤ (K:ℝ) by exact_mod_cast hK.le)
  have hK1 : 1 ≤ ((K+1:ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ K+1 by omega)
  have hp0 : 0 ≤ prefactor r K := by unfold prefactor; positivity
  have hp' : prefactor r K ≤ prefactor r K*((K+1:ℕ):ℝ)*CollatzFormal.GeneralG43.slope r K := by
    have h := mul_le_mul_of_nonneg_left hK1 hp0
    have h' := mul_le_mul_of_nonneg_left hs (mul_nonneg hp0 (by positivity : 0 ≤ ((K+1:ℕ):ℝ)))
    simp only [mul_one] at h h'
    exact h.trans h'
  have hn : 0 < (fixedGap r K).divisors.card := Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,(fixed_gap_pos r K (by omega)).ne'⟩⟩
  have hn' : 0 < ((fixedGap r K).divisors.card:ℝ) := by exact_mod_cast hn
  have hd : ((fixedGap r K).divisors.card:ℝ) ≤ Real.exp (eps/2*(r:ℝ)) := by
    rw [← Real.exp_log hn']
    exact Real.exp_le_exp.mpr (hN1 r K ((le_max_left _ _).trans hr) (by omega) hk)
  calc
    _ ≤ Real.exp (eps/2*(r:ℝ))*Real.exp (eps/2*(r:ℝ)) := mul_le_mul (hp'.trans (hp.trans hpoly)) hd hn'.le (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem attractive_bounded_slope_eventual (hgap : LogarithmicGapInput) (M beta u eps : ℝ)
    (hM : 1 ≤ M) (hb : 0 < beta) (hu : 0 ≤ u) (he : 0 < eps) :
    ∃ N : ℕ, ∀ r K : ℕ, N ≤ r → r ≤ K → (K:ℝ) ≤ M*((r+1:ℕ):ℝ) → r+1 ≤ K →
      sectorPartition (r+1) K beta (-u) ≤ Real.exp (((r+1:ℕ):ℝ)*(attractivePressure beta u+eps)) := by
  let a := eps/(4*(u+1))
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨N1,hN1⟩ := gapLoss_subextensive hgap M a hM ha
  obtain ⟨N2,hN2⟩ := sector_prefactor_subextensive M (eps/2) hM (by positivity)
  obtain ⟨N3,hN3⟩ := exists_nat_gt ((-1-Real.log (a/2))/(a/2))
  refine ⟨max (max N1 N2) N3,?_⟩
  intro r K hr _ hK hk
  let R : ℝ := (r+1:ℕ)
  have hR : 0 < R := by dsimp [R]; positivity
  have h12 := (le_max_left (max N1 N2) N3).trans hr
  have hr1 : N1 ≤ r+1 := ((le_max_left N1 N2).trans h12).trans (Nat.le_succ r)
  have hr2 : N2 ≤ r+1 := ((le_max_right N1 N2).trans h12).trans (Nat.le_succ r)
  have hN : (N3:ℝ) ≤ R := by dsimp [R]; exact_mod_cast ((le_max_right (max N1 N2) N3).trans hr).trans (Nat.le_succ r)
  have hB := (div_lt_iff₀ (show 0 < a/2 by positivity)).mp (hN3.trans_le hN)
  have hlog := log_linear_budget R (a/2) hR (by positivity)
  have hl : Real.log R ≤ a*R := by nlinarith only [hB,hlog]
  have hg := hN1 (r+1) K hr1 (by omega) hk hK
  have hau : u*(2*a) ≤ eps/2 := by
    have hx : (u+1)*(2*a)=eps/2 := by dsimp [a]; field_simp [show u+1 ≠ 0 by linarith] <;> ring
    linarith only [hx,ha]
  by_cases hEq : K=r+1
  · rw [hEq]
    apply (attractive_equal_sector_upper r beta u hb hu).trans
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg he.le hR.le]
  · have hlt : r+1 < K := by omega
    have hs := attractive_sector_upper (r+1) K (by omega) hlt beta u hb hu
    have hp := hN2 (r+1) K hr2 (by omega) hlt hK
    apply hs.trans
    calc
      _ ≤ Real.exp (eps/2*R)*Real.exp (R*attractivePressure beta u+eps/2*R) := by
        apply mul_le_mul hp _ (Real.exp_nonneg _) (Real.exp_nonneg _)
        apply Real.exp_le_exp.mpr
        have h1 := mul_le_mul_of_nonneg_left (add_le_add hg hl) hu
        have h2 := mul_le_mul_of_nonneg_right hau hR.le
        nlinarith only [h1,h2]
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

end CollatzFormal.GeneralG72

#print axioms CollatzFormal.GeneralG72.slope_scale
#print axioms CollatzFormal.GeneralG72.attractive_equal_sector_upper
#print axioms CollatzFormal.GeneralG72.attractive_sector_upper
#print axioms CollatzFormal.GeneralG72.sector_prefactor_subextensive
#print axioms CollatzFormal.GeneralG72.attractive_bounded_slope_eventual
