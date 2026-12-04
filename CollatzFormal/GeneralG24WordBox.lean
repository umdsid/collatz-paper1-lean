import CollatzFormal.GeneralG21Rotation
import CollatzFormal.GeneralG01AffineWords

open scoped BigOperators
namespace CollatzFormal.GeneralG24
open CollatzFormal.GeneralG01

/-- Finite box used only as an exhaustion of the unrestricted alphabet. -/
def wordBox (M : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | r+1 => ((Finset.range M).product (wordBox M r)).image (fun z => (z.1+1)::z.2)

theorem wordBox_mem (M r : ℕ) (w : List ℕ) :
    w ∈ wordBox M r ↔ w.length = r ∧ ∀ a ∈ w, 0 < a ∧ a ≤ M := by
  induction r generalizing w with
  | zero =>
    cases w <;> simp [wordBox]
  | succ r ih =>
    constructor
    · intro h
      change w ∈ ((Finset.range M).product (wordBox M r)).image (fun z : ℕ × List ℕ => (z.1+1)::z.2) at h
      obtain ⟨⟨a,v⟩,hv,rfl⟩ := Finset.mem_image.mp h
      have hp := Finset.mem_product.mp hv
      obtain ⟨hl,ha⟩ := (ih v).mp hp.2
      have ha' := Finset.mem_range.mp hp.1
      refine ⟨by simp [hl],?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with h | h
      · subst b; omega
      · exact ha b h
    · rintro ⟨hl,ha⟩
      cases w with
      | nil => simp at hl
      | cons a v =>
        have hb := ha a (by simp)
        have hv : v ∈ wordBox M r := (ih v).mpr ⟨by simpa using hl,fun b h => ha b (List.mem_cons_of_mem _ h)⟩
        change a::v ∈ ((Finset.range M).product (wordBox M r)).image (fun z : ℕ × List ℕ => (z.1+1)::z.2)
        apply Finset.mem_image.mpr
        refine ⟨(a-1,v),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),hv⟩,?_⟩
        have he : a-1+1 = a := by omega
        simp [he]

theorem wordBox_geometric_partition (M r : ℕ) (q : ℝ) :
    ∑ w ∈ wordBox M r, q^(valuationTotal w) = (∑ a ∈ Finset.range M, q^(a+1))^r := by
  induction r with
  | zero => simp [wordBox, valuationTotal]
  | succ r ih =>
    rw [wordBox, Finset.sum_image]
    · calc
        (∑ z ∈ (Finset.range M).product (wordBox M r),
            q ^ valuationTotal ((z.1 + 1) :: z.2)) =
            ∑ a ∈ Finset.range M, ∑ v ∈ wordBox M r,
              q ^ valuationTotal ((a + 1) :: v) := by
                first
                | exact Finset.sum_product (Finset.range M) (wordBox M r)
                    (fun z : ℕ × List ℕ => q ^ valuationTotal ((z.1 + 1) :: z.2))
                | exact Finset.sum_product (s := Finset.range M) (t := wordBox M r)
                    (f := fun z : ℕ × List ℕ => q ^ valuationTotal ((z.1 + 1) :: z.2))
        _ = ∑ a ∈ Finset.range M,
              q ^ (a + 1) * (∑ v ∈ wordBox M r, q ^ valuationTotal v) := by
                apply Finset.sum_congr rfl
                intro a ha
                simp only [valuationTotal, pow_add, Finset.mul_sum]
        _ = ∑ a ∈ Finset.range M,
              q ^ (a + 1) * (∑ b ∈ Finset.range M, q ^ (b + 1)) ^ r := by
                rw [ih]
        _ = (∑ a ∈ Finset.range M, q ^ (a + 1)) ^ (r + 1) := by
                rw [← Finset.sum_mul, pow_succ]
                <;> ring
    · rintro ⟨a,v⟩ _ ⟨b,w⟩ _ h
      have he : a+1 = b+1 ∧ v = w := by simpa using h
      have hab : a=b := by omega
      subst b; rw [he.2]

theorem fixed_total_weighted_count (W : Finset (List ℕ)) (M r K : ℕ) (q : ℝ)
    (hq : 0 ≤ q) (hsub : W ⊆ wordBox M r)
    (hK : ∀ w ∈ W, valuationTotal w = K) :
    (W.card : ℝ)*q^K ≤ (∑ a ∈ Finset.range M, q^(a+1))^r := by
  have h : ∑ w ∈ W, q^(valuationTotal w) ≤ ∑ w ∈ wordBox M r, q^(valuationTotal w) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => pow_nonneg hq _)
  rw [wordBox_geometric_partition] at h
  calc
    (W.card : ℝ)*q^K = ∑ _w ∈ W, q^K := by simp [nsmul_eq_mul]
    _ = ∑ w ∈ W, q^(valuationTotal w) := by
      apply Finset.sum_congr rfl
      intro w hw; rw [hK w hw]
    _ ≤ _ := h

theorem finite_geometric_identity (M : ℕ) (q : ℝ) :
    (1-q)*(∑ a ∈ Finset.range M, q^(a+1)) = q-q^(M+1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ,mul_add,ih,pow_succ q (M+1)]
    ring

theorem finite_geometric_upper (M : ℕ) (q : ℝ) (hq : 0 ≤ q) (h1 : q < 1) :
    ∑ a ∈ Finset.range M, q^(a+1) ≤ q/(1-q) := by
  apply (le_div_iff₀ (sub_pos.mpr h1)).2
  have h := finite_geometric_identity M q
  have hp := pow_nonneg hq (M+1)
  nlinarith only [h,hp]

theorem fixed_total_full_count (W : Finset (List ℕ)) (r K : ℕ) (q : ℝ)
    (hq : 0 ≤ q) (h1 : q < 1)
    (hw : ∀ w ∈ W, w.length=r ∧ valuationTotal w=K ∧ ∀ a ∈ w, 0 < a) :
    (W.card : ℝ)*q^K ≤ (q/(1-q))^r := by
  have hs : W ⊆ wordBox K r := by
    intro w hw'
    obtain ⟨hl,hK,hpos⟩ := hw w hw'
    apply (wordBox_mem K r w).mpr
    refine ⟨hl,fun a ha => ⟨hpos a ha,?_⟩⟩
    rw [← hK]
    exact CollatzFormal.GeneralG21.valuation_le_total w a ha
  apply (fixed_total_weighted_count W K r K q hq hs (fun w hw' => (hw w hw').2.1)).trans
  apply pow_le_pow_left₀ (Finset.sum_nonneg (fun a _ => pow_nonneg hq _))
  exact finite_geometric_upper K q hq h1

end CollatzFormal.GeneralG24

#print axioms CollatzFormal.GeneralG24.wordBox_mem
#print axioms CollatzFormal.GeneralG24.wordBox_geometric_partition
#print axioms CollatzFormal.GeneralG24.fixed_total_weighted_count
#print axioms CollatzFormal.GeneralG24.finite_geometric_identity
#print axioms CollatzFormal.GeneralG24.finite_geometric_upper
#print axioms CollatzFormal.GeneralG24.fixed_total_full_count
