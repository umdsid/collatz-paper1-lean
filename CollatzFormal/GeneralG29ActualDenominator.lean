import CollatzFormal.GeneralG21Rotation
import CollatzFormal.GeneralG09AllOneGround

open scoped BigOperators
namespace CollatzFormal.GeneralG29
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG13 CollatzFormal.GeneralG21 CollatzFormal.GeneralG09

def gap (w : List ℕ) : ℕ := (signedGap w).natAbs

def denominator (w : List ℕ) : ℕ := gap w / cancellation w

theorem nonzero_gap (w : List ℕ) (hK : 0 < valuationTotal w) : signedGap w ≠ 0 := by
  intro hz
  have hd : (2:ℤ) ∣ signedGap w := by rw [hz]; exact dvd_zero _
  obtain ⟨i,j,h⟩ := gap_two_unit _ _ 2 hK hd
  omega

theorem denominator_exact (w : List ℕ) :
    denominator w * cancellation w = gap w := by
  unfold denominator cancellation gap
  exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)

theorem denominator_pos (w : List ℕ) (hK : 0 < valuationTotal w) : 0 < denominator w := by
  have h := denominator_exact w
  have hg : gap w ≠ 0 := by
    unfold gap
    simpa using nonzero_gap w hK
  by_contra hn
  have hz : denominator w = 0 := by omega
  rw [hz,zero_mul] at h
  exact hg h.symm

theorem denominator_le_gap (w : List ℕ) : denominator w ≤ gap w := by
  unfold denominator
  exact Nat.div_le_self _ _

theorem denominator_all_one (r : ℕ) : denominator (List.replicate (r+1) 1) = 1 := by
  let w := List.replicate (r+1) 1
  have h : signedGap w = (translation w : ℤ) := by
    unfold signedGap
    have hh := all_one_translation (r+1)
    change 3^(r+1) = 2^(r+1)+translation w at hh
    have hh' : (3:ℤ)^(r+1)=(2:ℤ)^(r+1)+(translation w:ℤ) := by exact_mod_cast hh
    have hk : valuationTotal w = r+1 := all_one_total _
    rw [hk]
    have hl : w.length = r+1 := by simp [w]
    rw [hl]
    linarith
  have hgap : gap w = translation w := by unfold gap; rw [h]; simp
  have hpos : 0 < translation w := by
    have ho := CollatzFormal.GeneralG06.translation_odd 1 (List.replicate r 1) (by norm_num)
    have he : w = 1::List.replicate r 1 := by simp [w,List.replicate_succ]
    rw [← he] at ho
    omega
  have hc : cancellation w = translation w := by
    unfold cancellation
    change Nat.gcd (translation w) (gap w) = translation w
    rw [hgap,Nat.gcd_self]
  change denominator w = 1
  unfold denominator
  rw [hc,hgap]
  exact Nat.div_self hpos

end CollatzFormal.GeneralG29

#print axioms CollatzFormal.GeneralG29.nonzero_gap
#print axioms CollatzFormal.GeneralG29.denominator_exact
#print axioms CollatzFormal.GeneralG29.denominator_pos
#print axioms CollatzFormal.GeneralG29.denominator_le_gap
#print axioms CollatzFormal.GeneralG29.denominator_all_one
