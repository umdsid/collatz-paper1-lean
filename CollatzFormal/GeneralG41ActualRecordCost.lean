import CollatzFormal.GeneralG40ActualSuffixCost
import CollatzFormal.GeneralG25EntropyTangent

namespace CollatzFormal.GeneralG41
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG22 CollatzFormal.GeneralG39 CollatzFormal.GeneralG40
open CollatzFormal.GeneralG25

/-- A crossing of the actual integer translation forces the deleted-cost lower bound. -/
theorem actual_crossing_cost (z s : List ℕ) (d : ℕ) (k m : ℝ)
    (hd : 0 < d) (hr : 0 < (z++s).length)
    (hK : (valuationTotal (z++s) : ℝ) = ((z++s).length : ℝ)*k)
    (hc : ∀ j ≤ (z++s).length, centered (z++s) j ≤ 0)
    (hg : Real.log 3 ≤ m) (hk : k*Real.log 2 ≤ m)
    (hcross : d ≤ translation s) :
    Real.log (d:ℝ) - Real.log ((z++s).length:ℝ) ≤
      (s.length:ℝ)*m+((valuationTotal s:ℝ)-k*(s.length:ℝ))*Real.log 2 := by
  let E : ℝ := (s.length:ℝ)*m+((valuationTotal s:ℝ)-k*(s.length:ℝ))*Real.log 2
  have h := actual_suffix_cost z s k m hK (centered_prefix_real _ k hr hK hc) hg hk
  have hlen : (s.length:ℝ) ≤ ((z++s).length:ℝ) := by
    exact_mod_cast (show s.length ≤ (z++s).length by simp [List.length_append])
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hr' : 0 < ((z++s).length:ℝ) := by exact_mod_cast hr
  have hcross' : (d:ℝ) ≤ (translation s:ℝ) := by exact_mod_cast hcross
  have hbound : (d:ℝ) ≤ ((z++s).length:ℝ)*Real.exp E :=
    hcross'.trans (h.trans (mul_le_mul_of_nonneg_right hlen (Real.exp_nonneg _)))
  have hl := Real.log_le_log hd' hbound
  rw [Real.log_mul hr'.ne' (Real.exp_ne_zero _),Real.log_exp] at hl
  dsimp [E] at hl
  linarith

/-- The fixed-total prefix count at the *parent* slope k. Unlike a tangent
argument at the prefix slope, it also covers P=n and n=0. -/
theorem parent_slope_prefix_count (W : Finset (List ℕ)) (n P : ℕ) (k : ℝ)
    (hk : 1 < k)
    (hw : ∀ w ∈ W, w.length=n ∧ valuationTotal w=P ∧ ∀ a ∈ w, 0 < a) :
    (W.card:ℝ) ≤ Real.exp ((n:ℝ)*entropy k-
      ((n:ℝ)*k-(P:ℝ))*(Real.log k-Real.log (k-1))) := by
  let q : ℝ := (k-1)/k
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k-1 := by linarith
  have hq : 0 < q := div_pos hk1 hk0
  have hq1 : q < 1 := by
    dsimp [q]
    apply (div_lt_iff₀ hk0).2
    linarith
  by_cases hz : W.card=0
  · simp only [hz,Nat.cast_zero]
    positivity
  have hW : 0 < (W.card:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hz)
  have h := CollatzFormal.GeneralG24.fixed_total_full_count W n P q hq.le hq1 hw
  have hl := Real.log_le_log (mul_pos hW (pow_pos hq P)) h
  rw [Real.log_mul hW.ne' (pow_ne_zero P hq.ne'),Real.log_pow,Real.log_pow,
    Real.log_div hq.ne' (sub_pos.mpr hq1).ne'] at hl
  have hqlog : Real.log q = Real.log (k-1)-Real.log k := by
    dsimp [q]
    rw [Real.log_div hk1.ne' hk0.ne']
  have h1q : 1-q=1/k := by dsimp [q]; field_simp [hk0.ne'] <;> ring
  have h1qlog : Real.log (1-q) = -Real.log k := by
    rw [h1q,Real.log_div (by norm_num : (1:ℝ) ≠ 0) hk0.ne',Real.log_one,zero_sub]
  rw [hqlog,h1qlog] at hl
  rw [← Real.exp_log hW]
  apply Real.exp_le_exp.mpr
  unfold entropy
  nlinarith only [hl]

/-- Existence and cost of the actual record, in one theorem, for any word
with a prescribed common divisor. The prefix itself is retained. -/
theorem selected_record_cost (w : List ℕ) (d : ℕ) (k m : ℝ)
    (hd : 0 < d) (hr : 0 < w.length) (hp : ∀ a ∈ w, 0 < a)
    (hgcd : d ∣ (CollatzFormal.GeneralG13.signedGap w).natAbs)
    (ht : d ∣ translation w)
    (hK : (valuationTotal w:ℝ)=(w.length:ℝ)*k)
    (hg : Real.log 3 ≤ m) (hk : k*Real.log 2 ≤ m) :
    ∃ u v z : List ℕ, ∃ a : ℕ, ∃ s : List ℕ,
      w=u++v ∧ v++u=z++a::s ∧ translation s < d ∧
      d ∣ (CollatzFormal.GeneralG13.signedGap (v++u)).natAbs ∧ d ∣ translation (v++u) ∧
      0 ≤ (z.length:ℝ)*k-(valuationTotal z:ℝ) ∧
      Real.log (d:ℝ)-Real.log (w.length:ℝ) ≤
        ((a::s).length:ℝ)*m+((z.length:ℝ)*k-(valuationTotal z:ℝ))*Real.log 2 := by
  have hw : w ≠ [] := by intro hh; simp [hh] at hr
  obtain ⟨u,v,z,a,s,hs,hrot,hm,hlo,hhi,hgd,htr⟩ := actual_selected_record w d hd hw hp hgcd ht
  have hlen : (z++a::s).length=w.length := by
    rw [← hrot,hs]
    simp only [List.length_append]; omega
  have htotal : valuationTotal (z++a::s)=valuationTotal w := by
    rw [← hrot,hs]
    simp only [valuationTotal_append]; omega
  have hr' : 0 < (z++a::s).length := by rw [hlen]; exact hr
  have hK' : (valuationTotal (z++a::s):ℝ)=((z++a::s).length:ℝ)*k := by rw [htotal,hlen]; exact hK
  have hc : ∀ j ≤ (z++a::s).length, centered (z++a::s) j ≤ 0 := by
    intro j hj
    rw [← hrot]
    exact hm j (by rw [← hlen]; exact hj)
  have he := centered_prefix_real (z++a::s) k hr' hK' hc z.length (by simp [List.length_append])
  have hpref : prefixTotal (z++a::s) z.length=valuationTotal z := by
    have h := prefixTotal_seam z (a::s) 0
    simpa [prefixTotal_zero] using h
  rw [hpref] at he
  have hcost := actual_crossing_cost z (a::s) d k m hd hr' hK' hc hg hk hhi
  rw [hlen] at hcost
  have hsum : (valuationTotal (a::s):ℝ)-k*((a::s).length:ℝ)=
      (z.length:ℝ)*k-(valuationTotal z:ℝ) := by
    simp only [valuationTotal_append,List.length_append,Nat.cast_add] at hK'
    nlinarith only [hK']
  rw [hsum] at hcost
  exact ⟨u,v,z,a,s,hs,hrot,hlo,hgd,htr,sub_nonneg.mpr (by simpa only [mul_comm] using he),hcost⟩

end CollatzFormal.GeneralG41

#print axioms CollatzFormal.GeneralG41.actual_crossing_cost
#print axioms CollatzFormal.GeneralG41.parent_slope_prefix_count
#print axioms CollatzFormal.GeneralG41.selected_record_cost
