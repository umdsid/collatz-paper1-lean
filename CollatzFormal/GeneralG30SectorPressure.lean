import CollatzFormal.GeneralG04PressureChord

open scoped BigOperators
namespace CollatzFormal.GeneralG30
open CollatzFormal.GeneralG04

theorem sector_affine_max (s c m B beta kh u : ℝ)
    (hm : 0 < m) (hB : 0 ≤ B) (hBm : B ≤ m) :
    s-c*B-beta*kh-u*(m-B) ≤
    max (s-beta*kh-u*m) (s-c*m-beta*kh) := by
  let l := B/m
  have hl : 0 ≤ l := div_nonneg hB hm.le
  have hl1 : l ≤ 1 := (div_le_iff₀ hm).2 (by simpa using hBm)
  have he : l*m = B := by dsimp [l]; field_simp [hm.ne']
  have h := chord_le_max (s-c*m-beta*kh) (s-beta*kh-u*m) l hl hl1
  have he' : l*(s-c*m-beta*kh)+(1-l)*(s-beta*kh-u*m) = s-c*B-beta*kh-u*(m-B) := by
    calc
      _ = s-beta*kh-u*m+(u-c)*(l*m) := by ring
      _ = _ := by rw [he]; ring
  rw [he'] at h
  simpa only [max_comm] using h

theorem frozen_slope_bound (s c m kh h beta : ℝ)
    (hc : c*m = s) (hb : 0 ≤ beta) (hh : h ≤ kh) :
    s-c*m-beta*kh ≤ -beta*h := by
  have h1 := mul_le_mul_of_nonneg_left hh hb
  linarith

theorem large_slope_bound (k beta h : ℝ)
    (hk : 2 ≤ k) (hb : (Real.exp 1)⁻¹ ≤ beta*h) :
    Real.log (k-1)-beta*k*h ≤ -beta*h := by
  have hp : 0 < k-1 := by linarith
  have he := Real.log_le_sub_one_of_pos (div_pos hp (Real.exp_pos 1))
  rw [Real.log_div hp.ne' (Real.exp_pos 1).ne', Real.log_exp] at he
  have h := mul_le_mul_of_nonneg_left hb hp.le
  have hh : (k-1)/Real.exp 1 = (k-1)*(Real.exp 1)⁻¹ := by ring
  rw [hh] at he
  nlinarith only [he,h]

end CollatzFormal.GeneralG30

#print axioms CollatzFormal.GeneralG30.sector_affine_max
#print axioms CollatzFormal.GeneralG30.frozen_slope_bound
#print axioms CollatzFormal.GeneralG30.large_slope_bound
