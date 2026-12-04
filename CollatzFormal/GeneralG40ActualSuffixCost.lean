import CollatzFormal.GeneralG39SelectedDeletion
import CollatzFormal.GeneralG17SuffixEnvelope

namespace CollatzFormal.GeneralG40
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG22

/-- Real form of the centered-prefix inequality for the actual rotated list. -/
theorem centered_prefix_real (w : List ℕ) (k : ℝ) (hr : 0 < w.length)
    (hK : (valuationTotal w : ℝ) = (w.length : ℝ)*k)
    (hc : ∀ j ≤ w.length, centered w j ≤ 0) :
    ∀ j ≤ w.length, (prefixTotal w j : ℝ) ≤ k*(j : ℝ) := by
  intro j hj
  have hh := hc j hj
  unfold centered at hh
  have hh' : (w.length : ℝ)*(prefixTotal w j : ℝ) -
      (valuationTotal w : ℝ)*(j : ℝ) ≤ 0 := by exact_mod_cast hh
  rw [hK] at hh'
  have hr' : 0 < (w.length : ℝ) := by exact_mod_cast hr
  have hmul : (w.length : ℝ)*(prefixTotal w j : ℝ) ≤
      (w.length : ℝ)*(k*(j : ℝ)) := by
    calc
      _ ≤ ((w.length : ℝ)*k)*(j : ℝ) := sub_nonpos.mp hh'
      _ = _ := mul_assoc _ _ _
  by_contra h
  have hlt : k*(j : ℝ) < (prefixTotal w j : ℝ) := lt_of_not_ge h
  exact (not_lt_of_ge hmul) (mul_lt_mul_of_pos_left hlt hr')

/-- The excess bound for all prefixes of an actual suffix, not independent variables. -/
theorem suffix_prefix_real (z s : List ℕ) (k : ℝ)
    (hK : (valuationTotal (z++s) : ℝ) = ((z++s).length : ℝ)*k)
    (hc : ∀ j ≤ (z++s).length, (prefixTotal (z++s) j : ℝ) ≤ k*(j : ℝ)) :
    ∀ j ≤ s.length, (prefixTotal s j : ℝ) ≤ k*(j : ℝ)+
      ((valuationTotal s : ℝ)-k*(s.length : ℝ)) := by
  intro j hj
  have hj' : z.length+j ≤ (z++s).length := by simp only [List.length_append]; omega
  have hh := hc (z.length+j) hj'
  rw [prefixTotal_seam] at hh
  simp only [Nat.cast_add] at hh
  simp only [valuationTotal_append,List.length_append,Nat.cast_add] at hK
  nlinarith only [hh,hK]

/-- Explicit exponential identity for integer powers; avoids approximating logs. -/
theorem exp_nat_log (b : ℝ) (hb : 0 < b) (n : ℕ) :
    Real.exp ((n : ℝ)*Real.log b) = b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,Real.exp_add,ih,one_mul,Real.exp_log hb,pow_succ]

/-- The manuscript's suffix estimate, with harmless factor l instead of l/3.
The centered-prefix constraint refers to the actual word. -/
theorem actual_translation_exp_envelope (w : List ℕ) (k E m : ℝ)
    (hg : Real.log 3 ≤ m) (hk : k*Real.log 2 ≤ m)
    (hp : ∀ j ≤ w.length, (prefixTotal w j : ℝ) ≤ k*(j : ℝ)+E) :
    (translation w : ℝ) ≤ (w.length : ℝ)*Real.exp ((w.length : ℝ)*m+E*Real.log 2) := by
  induction w generalizing E with
  | nil => simp [translation]
  | cons a w ih =>
    have h0 : 0 ≤ E := by simpa [prefixTotal] using hp 0 (by simp)
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hm : 0 ≤ m := (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)).trans hg
    have ht : ∀ j ≤ w.length, (prefixTotal w j : ℝ) ≤ k*(j : ℝ)+(E+k-(a:ℝ)) := by
      intro j hj
      have hj' : j+1 ≤ (a::w).length := by simp; omega
      have hh := hp (j+1) hj'
      simp only [prefixTotal,Nat.cast_add,Nat.cast_one] at hh
      nlinarith only [hh]
    have htail := ih (E+k-(a:ℝ)) ht
    have hhead : (3:ℝ)^w.length ≤ Real.exp (((w.length:ℝ)+1)*m+E*Real.log 2) := by
      rw [← exp_nat_log 3 (by norm_num) w.length]
      apply Real.exp_le_exp.mpr
      have h1 := mul_le_mul_of_nonneg_left hg (show 0 ≤ (w.length:ℝ) by positivity)
      have h2 := mul_nonneg h0 hlog
      linarith
    have htail' : (2:ℝ)^a*(translation w:ℝ) ≤
        (w.length:ℝ)*Real.exp (((w.length:ℝ)+1)*m+E*Real.log 2) := by
      calc
        _ ≤ (2:ℝ)^a*((w.length:ℝ)*Real.exp ((w.length:ℝ)*m+(E+k-(a:ℝ))*Real.log 2)) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
        _ = (w.length:ℝ)*Real.exp ((w.length:ℝ)*m+(E+k)*Real.log 2) := by
          rw [← exp_nat_log 2 (by norm_num) a]
          calc
            _ = (w.length:ℝ)*(Real.exp ((a:ℝ)*Real.log 2)*Real.exp ((w.length:ℝ)*m+(E+k-(a:ℝ))*Real.log 2)) := by ring
            _ = _ := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.exp_le_exp.mpr
          nlinarith only [hk]
    simp only [translation,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,List.length_cons,Nat.cast_succ]
    calc
      _ ≤ Real.exp (((w.length:ℝ)+1)*m+E*Real.log 2) +
          (w.length:ℝ)*Real.exp (((w.length:ℝ)+1)*m+E*Real.log 2) := add_le_add hhead htail'
      _ = _ := by ring

theorem actual_suffix_cost (z s : List ℕ) (k m : ℝ)
    (hK : (valuationTotal (z++s) : ℝ) = ((z++s).length : ℝ)*k)
    (hc : ∀ j ≤ (z++s).length, (prefixTotal (z++s) j : ℝ) ≤ k*(j : ℝ))
    (hg : Real.log 3 ≤ m) (hk : k*Real.log 2 ≤ m) :
    (translation s : ℝ) ≤ (s.length : ℝ)*Real.exp
      ((s.length : ℝ)*m+((valuationTotal s : ℝ)-k*(s.length : ℝ))*Real.log 2) := by
  exact actual_translation_exp_envelope s k _ m hg hk (suffix_prefix_real z s k hK hc)

end CollatzFormal.GeneralG40

#print axioms CollatzFormal.GeneralG40.centered_prefix_real
#print axioms CollatzFormal.GeneralG40.suffix_prefix_real
#print axioms CollatzFormal.GeneralG40.exp_nat_log
#print axioms CollatzFormal.GeneralG40.actual_translation_exp_envelope
#print axioms CollatzFormal.GeneralG40.actual_suffix_cost
