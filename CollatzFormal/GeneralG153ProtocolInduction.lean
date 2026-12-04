import Mathlib
open scoped BigOperators
namespace CollatzFormal.GeneralG153
variable {ι : Type*}

/-- A weighted law propagated through successive quenches and kernels. -/
noncomputable def weightedLaw (S : Finset ι) (b : ℕ → ι → ℝ)
    (M : ℕ → ι → ι → ℝ) (Z : ℝ) : ℕ → ι → ℝ
  | 0, x => b 0 x/Z
  | n+1, y => ∑ x ∈ S, weightedLaw S b M Z n x * (b (n+1) x/b n x) * M n x y

/-- Full finite-protocol induction, not a one-step cancellation premise. -/
theorem weightedLaw_eq (S : Finset ι) (b : ℕ → ι → ℝ) (M : ℕ → ι → ι → ℝ)
    (Z : ℝ) (hZ : Z ≠ 0) (hb : ∀ n x, x ∈ S → b n x ≠ 0)
    (hi : ∀ n y, y ∈ S → (∑ x ∈ S, b (n+1) x*M n x y)=b (n+1) y) :
    ∀ n y, y ∈ S → weightedLaw S b M Z n y = b n y/Z := by
  intro n
  induction n with
  | zero => intro y hy; rfl
  | succ n ih =>
    intro y hy
    rw [weightedLaw]
    calc
      _ = ∑ x ∈ S, (b (n+1) x*M n x y)/Z := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [ih x hx]
        field_simp [hb n x hx, hZ] <;> ring
      _ = (∑ x ∈ S, b (n+1) x*M n x y)/Z := by rw [Finset.sum_div]
      _ = _ := by rw [hi n y hy]

theorem full_protocol_partition (S : Finset ι) (b : ℕ → ι → ℝ) (M : ℕ → ι → ι → ℝ)
    (Z : ℝ) (hZ : Z ≠ 0) (hb : ∀ n x, x ∈ S → b n x ≠ 0)
    (hi : ∀ n y, y ∈ S → (∑ x ∈ S, b (n+1) x*M n x y)=b (n+1) y) (n : ℕ) :
    (∑ y ∈ S, weightedLaw S b M Z n y) = (∑ y ∈ S, b n y)/Z := by
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl (fun y hy => weightedLaw_eq S b M Z hZ hb hi n y hy)
end CollatzFormal.GeneralG153
#print axioms CollatzFormal.GeneralG153.weightedLaw_eq
#print axioms CollatzFormal.GeneralG153.full_protocol_partition
