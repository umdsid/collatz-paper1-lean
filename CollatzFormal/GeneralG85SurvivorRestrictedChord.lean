import CollatzFormal.GeneralG82SurvivorConcentration

namespace CollatzFormal.GeneralG85

/-- Bucket exponent with ideal gap density g. k is the mean exponent,
a is the log-denominator density and c is the deletion coefficient. -/
def bucketRate (h g beta u k s c a : ℝ) : ℝ :=
  s-beta*h*k-u*a-c*(g-a)

/-- Exact chord of the two denominator endpoints. -/
theorem bucket_chord_identity (h g beta u k s c a : ℝ) (hg : 0 < g) :
    bucketRate h g beta u k s c a =
      (a/g)*(s-beta*h*k-u*g)+(1-a/g)*(s-beta*h*k-c*g) := by
  unfold bucketRate
  field_simp [hg.ne'] <;> ring

/-- Away from k=1 the frozen endpoint loses beta*h*(k-1).
This strict loss persists for every interior denominator density. -/
theorem interior_bucket_away_from_one (h g beta u k s c a eps delta : ℝ)
    (hh : 0 < h) (hg : 0 < g) (hb : 0 < beta)
    (he : 0 < eps) (hd : 0 < delta)
    (ha : 0 ≤ a) (ha' : a ≤ g-eps) (hk : 1+delta ≤ k)
    (hs : s ≤ c*g) (hf : s-beta*h*k-u*g ≤ -beta*h) :
    bucketRate h g beta u k s c a ≤ -beta*h-(eps/g)*(beta*h*delta) := by
  have htheta : 0 ≤ a/g := div_nonneg ha hg.le
  have hbar : eps/g ≤ 1-a/g := by
    apply (div_le_iff₀ hg).2
    have heq : (1-a/g)*g = g-a := by field_simp [hg.ne'] <;> ring
    linarith only [heq,ha']
  have hbar0 : 0 ≤ 1-a/g := (div_nonneg he.le hg.le).trans hbar
  have hbh : 0 ≤ beta*h := mul_nonneg hb.le hh.le
  have hkd := mul_le_mul_of_nonneg_left hk hbh
  have hfr : s-beta*h*k-c*g ≤ -beta*h-beta*h*delta := by nlinarith only [hs,hkd]
  have h1 := mul_le_mul_of_nonneg_left hf htheta
  have h2 := mul_le_mul_of_nonneg_left hfr hbar0
  have h3 := mul_le_mul_of_nonneg_right hbar (mul_nonneg hbh hd.le)
  rw [bucket_chord_identity h g beta u k s c a hg]
  nlinarith only [h1,h2,h3]

/-- Near k=1 the entropy is small and the nonzero denominator is costly. -/
theorem interior_bucket_near_one (h g beta u k s c a eps : ℝ)
    (hh : 0 < h) (hb : 0 < beta) (hu : 0 < u)
    (hk : 1 ≤ k) (hc : 0 ≤ c) (ha : eps ≤ a) (ha' : a ≤ g)
    (hs : s ≤ u*eps/2) :
    bucketRate h g beta u k s c a ≤ -beta*h-u*eps/2 := by
  have h1 := mul_le_mul_of_nonneg_left hk (mul_nonneg hb.le hh.le)
  have h2 := mul_le_mul_of_nonneg_left ha hu.le
  have h3 := mul_nonneg hc (sub_nonneg.mpr ha')
  unfold bucketRate
  nlinarith only [h1,h2,h3,hs]

/-- Uniform strict margin after separating near-ground and interior slopes.
The small-entropy estimate is an explicit assumption here. -/
theorem interior_bucket_uniform (h g beta u k s c a eps delta : ℝ)
    (hh : 0 < h) (hg : 0 < g) (hb : 0 < beta) (hu : 0 < u)
    (he : 0 < eps) (hd : 0 < delta)
    (hk : 1 ≤ k) (hc : 0 ≤ c) (ha : eps ≤ a) (ha' : a ≤ g-eps)
    (hs : s ≤ c*g) (hf : s-beta*h*k-u*g ≤ -beta*h)
    (hsmall : k < 1+delta → s ≤ u*eps/2) :
    bucketRate h g beta u k s c a ≤
      -beta*h-min (u*eps/2) ((eps/g)*(beta*h*delta)) := by
  by_cases hnear : k < 1+delta
  · have hbound := interior_bucket_near_one h g beta u k s c a eps hh hb hu hk hc ha (by linarith) (hsmall hnear)
    linarith only [hbound,min_le_left (u*eps/2) ((eps/g)*(beta*h*delta))]
  · have hbound := interior_bucket_away_from_one h g beta u k s c a eps delta hh hg hb he hd
      (by linarith) ha' (le_of_not_gt hnear) hs hf
    linarith only [hbound,min_le_right (u*eps/2) ((eps/g)*(beta*h*delta))]

theorem interior_margin_pos (h g beta u eps delta : ℝ)
    (hh : 0 < h) (hg : 0 < g) (hb : 0 < beta) (hu : 0 < u)
    (he : 0 < eps) (hd : 0 < delta) :
    0 < min (u*eps/2) ((eps/g)*(beta*h*delta)) := by
  exact lt_min (by positivity) (by positivity)

/-- Replacing the ideal gap by the actual gap costs at most its density loss,
provided the deletion coefficient is in [0,1]. -/
theorem actual_gap_correction (h g beta u k s c a ell : ℝ)
    (hc : c ≤ 1) (hl : 0 ≤ ell) :
    bucketRate h (g-ell) beta u k s c a ≤ bucketRate h g beta u k s c a+ell := by
  have h := mul_le_mul_of_nonneg_right hc hl
  unfold bucketRate
  nlinarith only [h]

end CollatzFormal.GeneralG85

#print axioms CollatzFormal.GeneralG85.bucket_chord_identity
#print axioms CollatzFormal.GeneralG85.interior_bucket_away_from_one
#print axioms CollatzFormal.GeneralG85.interior_bucket_near_one
#print axioms CollatzFormal.GeneralG85.interior_bucket_uniform
#print axioms CollatzFormal.GeneralG85.interior_margin_pos
#print axioms CollatzFormal.GeneralG85.actual_gap_correction
