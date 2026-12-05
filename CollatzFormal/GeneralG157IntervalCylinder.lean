import CollatzFormal.GeneralG12ExactCylinders

namespace CollatzFormal.GeneralG157
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG10 CollatzFormal.GeneralG11 CollatzFormal.GeneralG12

/-- Exact odd-index residue cylinder, with the representative given explicitly. -/
theorem odd_index_cylinder (w : List ℕ) (c : ℤ)
    (hc : ∀ n : ℤ, Cylinder w n ↔ (2:ℤ)^(valuationTotal w+1) ∣ n-(2*c+1)) :
    ∀ j : ℤ, Cylinder w (2*j+1) ↔ (2:ℤ)^(valuationTotal w) ∣ j-c := by
  intro j
  rw [hc]
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    rw [pow_succ] at hz
    nlinarith only [hz]
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    rw [pow_succ]
    nlinarith only [hz]

/-- Every positive valuation word has an exact cylinder on odd indices. -/
theorem exact_odd_index_cylinder (w : List ℕ) (hw : ∀ a ∈ w, 0 < a) :
    ∃ c : ℤ, ∀ j : ℤ, Cylinder w (2*j+1) ↔ (2:ℤ)^(valuationTotal w) ∣ j-c := by
  obtain ⟨n,hn⟩ := exact_cylinder w hw
  have hC : Cylinder w n := (hn n).2 (by simp)
  have ho : n % 2 = 1 := hC.1
  have he : n = 2*(n/2)+1 := by omega
  refine ⟨n/2, odd_index_cylinder w (n/2) ?_⟩
  intro x
  simpa only [← he] using hn x

/-- The integer quotient difference is within one of the interval length
    divided by the modulus. The endpoint remainder terms give the error. -/
theorem quotient_discrepancy (L M q : ℤ) (hq : 0 < q) :
    |(((L+M)/q-L/q:ℤ):ℝ) - (M:ℝ)/(q:ℝ)| < 1 := by
  have hqR : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq
  have h₁ : q*(L/q)+L%q=L := by
    first
    | simpa only [add_comm,mul_comm] using Int.emod_add_ediv L q
    | simpa only [add_comm,mul_comm] using Int.ediv_mul_add_emod L q
    | simpa only [add_comm,mul_comm] using Int.emod_add_mul_ediv L q
    | exact?
  have h₂ : q*((L+M)/q)+(L+M)%q=L+M := by
    first
    | simpa only [add_comm,mul_comm] using Int.emod_add_ediv (L+M) q
    | simpa only [add_comm,mul_comm] using Int.ediv_mul_add_emod (L+M) q
    | simpa only [add_comm,mul_comm] using Int.emod_add_mul_ediv (L+M) q
    | exact?
  have ha : 0 ≤ L%q := Int.emod_nonneg _ hq.ne'
  have hb : L%q < q := Int.emod_lt_of_pos _ hq
  have hc : 0 ≤ (L+M)%q := Int.emod_nonneg _ hq.ne'
  have hd : (L+M)%q < q := Int.emod_lt_of_pos _ hq
  have h₁R : (q:ℝ)*(L/q:ℤ)+(L%q:ℤ)=(L:ℝ) := by exact_mod_cast h₁
  have h₂R : (q:ℝ)*((L+M)/q:ℤ)+((L+M)%q:ℤ)=((L+M:ℤ):ℝ) := by exact_mod_cast h₂
  have haR : (0:ℝ) ≤ ((L%q:ℤ):ℝ) := by exact_mod_cast ha
  have hbR : ((L%q:ℤ):ℝ) < (q:ℝ) := by exact_mod_cast hb
  have hcR : (0:ℝ) ≤ (((L+M)%q:ℤ):ℝ) := by exact_mod_cast hc
  have hdR : (((L+M)%q:ℤ):ℝ) < (q:ℝ) := by exact_mod_cast hd
  have he : (((L+M)/q-L/q:ℤ):ℝ) - (M:ℝ)/(q:ℝ) =
      (((L%q:ℤ):ℝ)-(((L+M)%q:ℤ):ℝ))/(q:ℝ) := by
    push_cast at h₂R ⊢
    field_simp [hqR.ne']
    first
    | linarith only [h₁R,h₂R]
    | linear_combination h₂R-h₁R
    | nlinarith only [h₁R,h₂R]
  rw [he,abs_div,abs_of_pos hqR]
  apply (div_lt_iff₀ hqR).2
  rw [one_mul,abs_lt]
  constructor <;> linarith
end CollatzFormal.GeneralG157

#print axioms CollatzFormal.GeneralG157.odd_index_cylinder
#print axioms CollatzFormal.GeneralG157.exact_odd_index_cylinder
#print axioms CollatzFormal.GeneralG157.quotient_discrepancy
