import CollatzFormal.GeneralG16CenteredCut
import CollatzFormal.GeneralG21Rotation

open scoped BigOperators
namespace CollatzFormal.GeneralG22
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG16

def prefixTotal : List ℕ → ℕ → ℕ
  | [], _ => 0
  | _::_, 0 => 0
  | a::w, j+1 => a + prefixTotal w j

theorem prefixTotal_take (w : List ℕ) (j : ℕ) :
    prefixTotal w j = valuationTotal (w.take j) := by
  induction w generalizing j with
  | nil => simp [prefixTotal, valuationTotal]
  | cons a w ih =>
    cases j with
    | zero => simp [prefixTotal, valuationTotal]
    | succ j => simp [prefixTotal, valuationTotal, ih]

theorem prefixTotal_seam (u v : List ℕ) (j : ℕ) :
    prefixTotal (u++v) (u.length+j) = valuationTotal u + prefixTotal v j := by
  induction u with
  | nil => simp [valuationTotal]
  | cons a u ih =>
    have he : (a::u).length+j = (u.length+j)+1 := by simp; omega
    rw [he]
    simp [prefixTotal, valuationTotal, ih, Nat.add_assoc]

theorem prefixTotal_full (w : List ℕ) : prefixTotal w w.length = valuationTotal w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [prefixTotal, valuationTotal, ih]

def centered (w : List ℕ) (j : ℕ) : ℤ :=
  (w.length : ℤ)*(prefixTotal w j : ℤ) - (valuationTotal w : ℤ)*(j:ℤ)

theorem actual_walk_closed (w : List ℕ) : centered w w.length = centered w 0 := by
  have hzero : prefixTotal w 0 = 0 := by cases w <;> rfl
  simp only [centered, prefixTotal_full, hzero, Nat.cast_zero, mul_zero, sub_zero] <;> ring

theorem actual_centered_max (w : List ℕ) :
    ∃ j ≤ w.length, ∀ i ≤ w.length, cutWalk (centered w) w.length j i ≤ 0 := by
  exact centered_cut_nonpositive (centered w) w.length (actual_walk_closed w)

theorem prefixTotal_zero (w : List ℕ) : prefixTotal w 0 = 0 := by
  cases w <;> rfl

theorem prefixTotal_before_seam (u v : List ℕ) (i : ℕ) (hi : i ≤ u.length) :
    prefixTotal (u++v) i = prefixTotal u i := by
  induction u generalizing i with
  | nil =>
    have he : i=0 := by simp at hi; omega
    subst i
    simp [prefixTotal_zero]
  | cons a u ih =>
    cases i with
    | zero => simp [prefixTotal]
    | succ i =>
      have hi' : i ≤ u.length := by simpa using hi
      simp [prefixTotal, ih i hi']

theorem actual_rotation_cut (u v : List ℕ) (i : ℕ)
    (hi : i ≤ (u++v).length) :
    centered (v++u) i = cutWalk (centered (u++v)) (u++v).length u.length i := by
  have hbase : prefixTotal (u++v) u.length = valuationTotal u := by
    have h := prefixTotal_seam u v 0
    simpa [prefixTotal_zero] using h
  have hclosed : centered (u++v) (u++v).length = centered (u++v) 0 := actual_walk_closed _
  unfold cutWalk
  split_ifs with h
  · have hiv : i ≤ v.length := by simp only [List.length_append] at h; omega
    have h1 := prefixTotal_before_seam v u i hiv
    have h2 := prefixTotal_seam u v i
    unfold centered
    rw [h1,h2,hbase]
    simp only [List.length_append,valuationTotal_append,Nat.cast_add]
    ring
  · have hiv : v.length ≤ i := by simp only [List.length_append] at h; omega
    let j := i-v.length
    have hij : i=v.length+j := by dsimp [j]; omega
    have hj : j ≤ u.length := by simp only [List.length_append] at hi; dsimp [j]; omega
    have he : u.length+i-(u++v).length = j := by simp only [List.length_append]; dsimp [j]; omega
    have h1 : prefixTotal (v++u) i = valuationTotal v+prefixTotal u j := by rw [hij]; exact prefixTotal_seam v u j
    have h2 := prefixTotal_before_seam u v j hj
    rw [he,hclosed]
    unfold centered
    rw [h1,h2,hbase,prefixTotal_zero]
    simp only [List.length_append,valuationTotal_append,Nat.cast_add,Nat.cast_zero,mul_zero]
    have hij' : (i:ℤ) = (v.length:ℤ)+(j:ℤ) := by exact_mod_cast hij
    rw [hij']
    ring

theorem actual_nonpositive_rotation (w : List ℕ) :
    ∃ u v : List ℕ, w=u++v ∧ ∀ i ≤ w.length, centered (v++u) i ≤ 0 := by
  obtain ⟨j,hj,hmax⟩ := actual_centered_max w
  let u := w.take j
  let v := w.drop j
  have hsplit : u++v=w := List.take_append_drop j w
  have hu : u.length=j := by simp [u,List.length_take,Nat.min_eq_left hj]
  refine ⟨u,v,hsplit.symm,?_⟩
  intro i hi
  have hi' : i ≤ (u++v).length := by rw [hsplit]; exact hi
  rw [actual_rotation_cut u v i hi',hsplit,hu]
  exact hmax i hi

end CollatzFormal.GeneralG22

#print axioms CollatzFormal.GeneralG22.prefixTotal_take
#print axioms CollatzFormal.GeneralG22.prefixTotal_seam
#print axioms CollatzFormal.GeneralG22.prefixTotal_full
#print axioms CollatzFormal.GeneralG22.actual_walk_closed
#print axioms CollatzFormal.GeneralG22.actual_centered_max
#print axioms CollatzFormal.GeneralG22.prefixTotal_zero
#print axioms CollatzFormal.GeneralG22.prefixTotal_before_seam
#print axioms CollatzFormal.GeneralG22.actual_rotation_cut
#print axioms CollatzFormal.GeneralG22.actual_nonpositive_rotation
