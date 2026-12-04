import CollatzFormal.GeneralG81SurvivorPhaseResponse

open scoped BigOperators
namespace CollatzFormal.GeneralG82
open CollatzFormal.GeneralG25 CollatzFormal.GeneralG44 CollatzFormal.GeneralG47
open CollatzFormal.GeneralG54 CollatzFormal.GeneralG57 CollatzFormal.GeneralG63
open CollatzFormal.GeneralG65 CollatzFormal.GeneralG66 CollatzFormal.GeneralG67
open CollatzFormal.GeneralG74 CollatzFormal.GeneralG75 CollatzFormal.GeneralG76
open CollatzFormal.GeneralG74 CollatzFormal.GeneralG76 CollatzFormal.GeneralG80
open CollatzFormal.GeneralG81

/-- K is the total exponent and D is the logarithm of the reduced denominator.
Both observables are extensive. A projected tail is normalized by depth R. -/
noncomputable def jointPartition {α : Type*} (S : Finset α) (K D : α → ℝ)
    (beta t : ℝ) : ℝ :=
  ∑ i ∈ S, Real.exp (-beta*K i*Real.log 2+t*D i)

noncomputable def jointPressure {α : Type*} (R : ℝ) (S : Finset α)
    (K D : α → ℝ) (beta t : ℝ) : ℝ :=
  Real.log (jointPartition S K D beta t)/R

theorem jointPartition_pos {α : Type*} (S : Finset α) (K D : α → ℝ)
    (beta t : ℝ) (hS : S.Nonempty) : 0 < jointPartition S K D beta t := by
  unfold jointPartition
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) hS

/-- Exact exponential tilting; p couples to K and q to log D. -/
theorem joint_tilt_identity {α : Type*} (S : Finset α) (K D : α → ℝ)
    (beta t p q : ℝ) :
    (∑ i ∈ S, Real.exp (-beta*K i*Real.log 2+t*D i)*Real.exp (p*K i+q*D i)) =
      jointPartition S K D (beta-p/Real.log 2) (t+q) := by
  have hh : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hph : p/Real.log 2*Real.log 2=p := div_mul_cancel₀ _ hh
  unfold jointPartition
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Real.exp_add]
  congr 1
  have hk : (p/Real.log 2*Real.log 2)*K i = p*K i :=
    congrArg (fun z : ℝ => z*K i) hph
  nlinarith only [hk]

/-- Weighted restricted sums: a deterministic Chernoff inequality. -/
theorem projected_partition_bound {α : Type*} (S E : Finset α) (K D : α → ℝ)
    (beta t p q R a : ℝ) (hE : E ⊆ S)
    (ha : ∀ i ∈ E, R*a ≤ p*K i+q*D i) :
    jointPartition E K D beta t ≤ Real.exp (-R*a)*
      jointPartition S K D (beta-p/Real.log 2) (t+q) := by
  classical
  have hh : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hph : p/Real.log 2*Real.log 2=p := div_mul_cancel₀ _ hh
  unfold jointPartition
  calc
    _ ≤ ∑ i ∈ E, Real.exp (-R*a)*Real.exp (-(beta-p/Real.log 2)*K i*Real.log 2+(t+q)*D i) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hk : (p/Real.log 2*Real.log 2)*K i = p*K i :=
        congrArg (fun z : ℝ => z*K i) hph
      nlinarith only [hk,ha i hi]
    _ = Real.exp (-R*a)*(∑ i ∈ E, Real.exp (-(beta-p/Real.log 2)*K i*Real.log 2+(t+q)*D i)) := by
      rw [Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      exact Finset.sum_le_sum_of_subset_of_nonneg hE (fun i _ _ => Real.exp_nonneg _)

/-- The probability version uses the exact finite-volume partition ratio. -/
theorem projected_gibbs_bound {α : Type*} (S E : Finset α) (K D : α → ℝ)
    (beta t p q R a : ℝ) (hR : 0 < R) (hS : S.Nonempty) (hE : E ⊆ S)
    (ha : ∀ i ∈ E, R*a ≤ p*K i+q*D i) :
    jointPartition E K D beta t / jointPartition S K D beta t ≤
      Real.exp (R*(jointPressure R S K D (beta-p/Real.log 2) (t+q)-
        jointPressure R S K D beta t-a)) := by
  let Z := jointPartition S K D beta t
  let Z' := jointPartition S K D (beta-p/Real.log 2) (t+q)
  have hz : 0 < Z := jointPartition_pos S K D beta t hS
  have hz' : 0 < Z' := jointPartition_pos S K D (beta-p/Real.log 2) (t+q) hS
  have hb := projected_partition_bound S E K D beta t p q R a hE ha
  change jointPartition E K D beta t ≤ Real.exp (-R*a)*Z' at hb
  change jointPartition E K D beta t/Z ≤ Real.exp (R*(Real.log Z'/R-Real.log Z/R-a))
  apply (div_le_iff₀ hz).2
  have he : R*(Real.log Z'/R-Real.log Z/R-a)+Real.log Z = -R*a+Real.log Z' := by
    field_simp [hR.ne'] <;> ring
  calc
    _ ≤ Real.exp (-R*a)*Z' := hb
    _ = Real.exp (-R*a)*Real.exp (Real.log Z') := by rw [Real.exp_log hz']
    _ = Real.exp (R*(Real.log Z'/R-Real.log Z/R-a))*Real.exp (Real.log Z) := by
      rw [← Real.exp_add,← Real.exp_add,he]
    _ = _ := by rw [Real.exp_log hz]

/-- The strict pressure margin persists at sufficiently large finite depth. -/
theorem eventual_pressure_margin (P Q : ℕ → ℝ) (p q a c : ℝ)
    (hp : Filter.Tendsto P Filter.atTop (nhds p))
    (hq : Filter.Tendsto Q Filter.atTop (nhds q))
    (hc : 0 < c) (hm : q-p-a ≤ -2*c) :
    ∃ N : ℕ, ∀ r ≥ N, Q r-P r-a ≤ -c := by
  obtain ⟨N1,hN1⟩ := Metric.tendsto_atTop.1 hp (c/2) (by positivity)
  obtain ⟨N2,hN2⟩ := Metric.tendsto_atTop.1 hq (c/2) (by positivity)
  refine ⟨max N1 N2,?_⟩
  intro r hr
  have h1 := hN1 r ((le_max_left _ _).trans hr)
  have h2 := hN2 r ((le_max_right _ _).trans hr)
  rw [Real.dist_eq,abs_lt] at h1 h2
  linarith only [h1.1,h2.2,hm]

/-- Exponential concentration in a strict supporting direction. The family
S,K,D is arbitrary; no iid or mixing hypothesis is used. -/
theorem eventual_projected_tail {α : Type*} (S E : ℕ → Finset α)
    (K D : ℕ → α → ℝ) (beta t p q a c P Q : ℝ)
    (hS : ∀ r, (S r).Nonempty) (hE : ∀ r, E r ⊆ S r)
    (ha : ∀ r i, i ∈ E r → ((r+1:ℕ):ℝ)*a ≤ p*K r i+q*D r i)
    (hp : Filter.Tendsto (fun r : ℕ => jointPressure ((r+1:ℕ):ℝ) (S r) (K r) (D r) beta t) Filter.atTop (nhds P))
    (hq : Filter.Tendsto (fun r : ℕ => jointPressure ((r+1:ℕ):ℝ) (S r) (K r) (D r) (beta-p/Real.log 2) (t+q)) Filter.atTop (nhds Q))
    (hc : 0 < c) (hm : Q-P-a ≤ -2*c) :
    ∃ N : ℕ, ∀ r ≥ N, jointPartition (E r) (K r) (D r) beta t /
      jointPartition (S r) (K r) (D r) beta t ≤ Real.exp (-c*((r+1:ℕ):ℝ)) := by
  obtain ⟨N,hN⟩ := eventual_pressure_margin _ _ P Q a c hp hq hc hm
  refine ⟨N,?_⟩
  intro r hr
  let R : ℝ := (r+1:ℕ)
  have hR : 0 < R := by dsimp [R]; positivity
  apply (projected_gibbs_bound (S r) (E r) (K r) (D r) beta t p q R a hR (hS r) (hE r) (ha r)).trans
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (hN r hr) hR.le
  change R*(jointPressure R (S r) (K r) (D r) (beta-p/Real.log 2) (t+q)-jointPressure R (S r) (K r) (D r) beta t-a) ≤ _
  nlinarith only [h]

/-- Actual survivor-pressure specialization, with the finite-word partition
identification explicit. hlink is an obligation, not an asserted axiom. -/
theorem survivor_projected_tail_of_partition_bridge {α : Type*} (S E : ℕ → Finset α)
    (K D : ℕ → α → ℝ) (beta t p q a c : ℝ)
    (hgap : SurvivorGapBudget) (hb : 0 < beta) (ht : t < beta)
    (hb' : 0 < beta-p/Real.log 2) (ht' : t+q < beta-p/Real.log 2)
    (hS : ∀ r, (S r).Nonempty) (hE : ∀ r, E r ⊆ S r)
    (ha : ∀ r i, i ∈ E r → ((r+1:ℕ):ℝ)*a ≤ p*K r i+q*D r i)
    (hlink : ∀ r b v, jointPressure ((r+1:ℕ):ℝ) (S r) (K r) (D r) b v = survivorPressure (r+1) b v)
    (hc : 0 < c) (hm : survivorLimit (beta-p/Real.log 2) (t+q)-survivorLimit beta t-a ≤ -2*c) :
    ∃ N : ℕ, ∀ r ≥ N, jointPartition (E r) (K r) (D r) beta t /
      jointPartition (S r) (K r) (D r) beta t ≤ Real.exp (-c*((r+1:ℕ):ℝ)) := by
  have hp : Filter.Tendsto (fun r : ℕ => jointPressure ((r+1:ℕ):ℝ) (S r) (K r) (D r) beta t) Filter.atTop (nhds (survivorLimit beta t)) := by
    simpa only [hlink] using survivor_pressure_limit_of_budget hgap beta t hb ht
  have hq : Filter.Tendsto (fun r : ℕ => jointPressure ((r+1:ℕ):ℝ) (S r) (K r) (D r) (beta-p/Real.log 2) (t+q)) Filter.atTop (nhds (survivorLimit (beta-p/Real.log 2) (t+q))) := by
    simpa only [hlink] using survivor_pressure_limit_of_budget hgap (beta-p/Real.log 2) (t+q) hb' ht'
  exact eventual_projected_tail S E K D beta t p q a c _ _ hS hE ha hp hq hc hm

end CollatzFormal.GeneralG82

#print axioms CollatzFormal.GeneralG82.jointPartition_pos
#print axioms CollatzFormal.GeneralG82.joint_tilt_identity
#print axioms CollatzFormal.GeneralG82.projected_partition_bound
#print axioms CollatzFormal.GeneralG82.projected_gibbs_bound
#print axioms CollatzFormal.GeneralG82.eventual_pressure_margin
#print axioms CollatzFormal.GeneralG82.eventual_projected_tail
#print axioms CollatzFormal.GeneralG82.survivor_projected_tail_of_partition_bridge
