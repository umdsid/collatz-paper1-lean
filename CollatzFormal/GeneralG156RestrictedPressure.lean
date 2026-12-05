import CollatzFormal.GeneralG79SurvivorPressureLimit
import CollatzFormal.GeneralG96ArithmeticBlockSemigroup

open scoped BigOperators
namespace CollatzFormal.GeneralG156
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG96
open CollatzFormal.GeneralG31 CollatzFormal.GeneralG74 CollatzFormal.GeneralG76

def repeatWord (w : List ℕ) : ℕ → List ℕ
  | 0 => []
  | m+1 => w ++ repeatWord w m

theorem repeat_length_total (w : List ℕ) (m : ℕ) :
    (repeatWord w m).length = m*w.length ∧ valuationTotal (repeatWord w m)=m*valuationTotal w := by
  induction m with
  | zero => simp [repeatWord,valuationTotal]
  | succ m ih => simp only [repeatWord,List.length_append,valuationTotal_append,ih.1,ih.2,Nat.succ_eq_add_one]; constructor <;> ring

/-- Every exact rational fixed point is retained under repetition. -/
theorem repeated_fixed_point (w : List ℕ) (m : ℕ) (q : ℤ) (h : CollatzFormal.GeneralG96.Rel (wordBlock w) q q) :
    CollatzFormal.GeneralG96.Rel (wordBlock (repeatWord w m)) q q := by
  induction m with
  | zero => simp [repeatWord,wordBlock,unitBlock,CollatzFormal.GeneralG96.Rel]
  | succ m ih => rw [repeatWord,word_append]; exact rel_comp _ _ _ _ _ h ih

/-- Counting loss from two excluded subfamilies, without independence. -/
theorem retained_count {α : Type*} [DecidableEq α] (W U V : Finset α)
    (hU : U ⊆ W) (hV : V ⊆ W) :
    W.card ≤ (W \ (U ∪ V)).card + U.card + V.card := by
  have hsub : U ∪ V ⊆ W := Finset.union_subset hU hV
  have h := Finset.card_sdiff_add_card_eq_card hsub
  have hu := Finset.card_union_le U V
  omega

/-- A positive entropy rate suppresses the half-length root cost. -/
theorem half_root_decay (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    Real.exp (r*s/2) / Real.exp (r*s) = Real.exp (-(r*s)/2) ∧
      Real.exp (-(r*s)/2) < 1 := by
  constructor
  · rw [← Real.exp_sub]; congr 1; ring
  · rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by nlinarith [mul_pos hr hs])

/-- Integrated limit bridge: restricted pressures squeeze to the fluid limit
    once the retained high-denominator sector lower bound is supplied. -/
theorem restricted_fluid_limit (beta t : ℝ) (R : ℕ → ℝ)
    (hbranch : -beta*Real.log 2 ≤ survivorFluid beta t)
    (hupper : ∀ r, R r ≤ survivorPressure (r+1) beta t)
    (hfull : Filter.Tendsto (fun r : ℕ => survivorPressure (r+1) beta t) Filter.atTop (nhds (survivorLimit beta t)))
    (hlower : ∀ e > 0, ∃ N : ℕ, ∀ r ≥ N, survivorFluid beta t-e ≤ R r) :
    Filter.Tendsto R Filter.atTop (nhds (survivorFluid beta t)) := by
  have heq : survivorLimit beta t=survivorFluid beta t := max_eq_right hbranch
  rw [heq] at hfull
  apply Metric.tendsto_atTop.2
  intro e he
  obtain ⟨N₁,h₁⟩ := Metric.tendsto_atTop.1 hfull (e/2) (by positivity)
  obtain ⟨N₂,h₂⟩ := hlower (e/2) (by positivity)
  refine ⟨max N₁ N₂,?_⟩
  intro r hr
  have ha := h₁ r ((le_max_left _ _).trans hr)
  have hb := h₂ r ((le_max_right _ _).trans hr)
  rw [Real.dist_eq,abs_lt] at ha ⊢
  constructor <;> linarith [hupper r]
end CollatzFormal.GeneralG156
namespace CollatzFormal.GeneralG156
open CollatzFormal.GeneralG96
/-- Numerator/denominator fixed point, valid without assuming an integer fixed point. -/
theorem repeated_rational_fixed_point (w : List ℕ) (m : ℕ) (p d : ℤ)
    (h : (wordBlock w).den*p=(wordBlock w).num*p+(wordBlock w).add*d) :
    (wordBlock (repeatWord w m)).den*p=(wordBlock (repeatWord w m)).num*p+(wordBlock (repeatWord w m)).add*d := by
  induction m with
  | zero => simp [repeatWord,wordBlock,unitBlock]
  | succ m ih =>
    rw [repeatWord,word_append]
    simp only [compose]
    calc
      _ = (wordBlock w).den*((wordBlock (repeatWord w m)).den*p) := by ring
      _ = (wordBlock w).den*((wordBlock (repeatWord w m)).num*p+(wordBlock (repeatWord w m)).add*d) := by rw [ih]
      _ = (wordBlock (repeatWord w m)).num*((wordBlock w).den*p)+(wordBlock w).den*(wordBlock (repeatWord w m)).add*d := by ring
      _ = _ := by rw [h]; ring
end CollatzFormal.GeneralG156

#print axioms CollatzFormal.GeneralG156.repeat_length_total
#print axioms CollatzFormal.GeneralG156.repeated_fixed_point
#print axioms CollatzFormal.GeneralG156.retained_count
#print axioms CollatzFormal.GeneralG156.half_root_decay
#print axioms CollatzFormal.GeneralG156.restricted_fluid_limit
#print axioms CollatzFormal.GeneralG156.repeated_rational_fixed_point
