import CollatzFormal.GeneralG24WordBox
import Mathlib

open scoped BigOperators
namespace CollatzFormal.GeneralG25
noncomputable def entropy (k : ℝ) : ℝ := k*Real.log k-(k-1)*Real.log (k-1)

theorem entropy_tangent (k x : ℝ) (hk : 1 < k) (hx : 1 < x) :
    entropy x ≤ entropy k+(x-k)*(Real.log k-Real.log (k-1)) := by
  have hk0 : 0 < k := by linarith
  have hx0 : 0 < x := by linarith
  have ha : 0 < x-1 := by linarith
  have hb : 0 < k-1 := by linarith
  have h3 := Real.log_le_sub_one_of_pos (div_pos (div_pos hb hk0) (div_pos ha hx0))
  rw [Real.log_div (div_pos hb hk0).ne' (div_pos ha hx0).ne',Real.log_div hb.ne' hk0.ne',Real.log_div ha.ne' hx0.ne'] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 ha.le
  have h6 := Real.log_le_sub_one_of_pos (div_pos hx0 hk0)
  rw [Real.log_div hx0.ne' hk0.ne'] at h6
  have h7 : x/k-1+(x-1)*((k-1)/k/((x-1)/x)-1) = 0 := by
    field_simp [hk0.ne', hx0.ne', ha.ne']
    <;> ring
  unfold entropy
  nlinarith only [h6,h4,h7]

theorem entropy_chord_coefficient (k s sp h m : ℝ)
    (hk : 1 ≤ k) (hs : s ≤ k*sp) (hh : 0 < h) (hm : k*h ≤ m)
    (hsp : 0 ≤ sp) : s/m ≤ sp/h := by
  have hkh : h ≤ k*h := by
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right hk hh.le)
  have hm0 : 0 < m := lt_of_lt_of_le hh (le_trans hkh hm)
  apply (div_le_div_iff₀ hm0 hh).2
  have h1 := mul_le_mul_of_nonneg_right hs hh.le
  have h2 := mul_le_mul_of_nonneg_right hm hsp
  nlinarith only [h1,h2]

theorem unrestricted_entropy_upper (W : Finset (List ℕ)) (r K : ℕ) (k : ℝ)
    (hr : 0 < r) (hk : 1 < k) (hrel : (K:ℝ)=(r:ℝ)*k)
    (hW : 0 < W.card)
    (hw : ∀ w ∈ W, w.length=r ∧ CollatzFormal.GeneralG01.valuationTotal w=K ∧ ∀ a ∈ w, 0 < a) :
    Real.log (W.card : ℝ) ≤ (r:ℝ)*entropy k := by
  let q : ℝ := (k-1)/k
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k-1 := by linarith
  have hq : 0 < q := div_pos hk1 hk0
  have hq1 : q < 1 := by
    dsimp [q]
    apply (div_lt_iff₀ hk0).2
    linarith
  have hc : 0 < (W.card : ℝ) := by exact_mod_cast hW
  have h := CollatzFormal.GeneralG24.fixed_total_full_count W r K q hq.le hq1 hw
  have hlog := Real.log_le_log (mul_pos hc (pow_pos hq K)) h
  rw [Real.log_mul hc.ne' (pow_ne_zero K hq.ne'),Real.log_pow,Real.log_pow,
    Real.log_div hq.ne' (sub_pos.mpr hq1).ne'] at hlog
  have hqlog : Real.log q = Real.log (k-1)-Real.log k := by
    dsimp [q]; rw [Real.log_div hk1.ne' hk0.ne']
  have h1q : 1-q=1/k := by dsimp [q]; field_simp [hk0.ne'] <;> ring
  have h1qlog : Real.log (1-q) = -Real.log k := by
    rw [h1q,Real.log_div (by norm_num : (1:ℝ) ≠ 0) hk0.ne',Real.log_one,zero_sub]
  rw [hqlog,h1qlog,hrel] at hlog
  unfold entropy
  nlinarith only [hlog]

end CollatzFormal.GeneralG25

#print axioms CollatzFormal.GeneralG25.entropy_tangent
#print axioms CollatzFormal.GeneralG25.entropy_chord_coefficient
#print axioms CollatzFormal.GeneralG25.unrestricted_entropy_upper
