import CollatzFormal.GeneralG41ActualRecordCost
import CollatzFormal.GeneralG26DeletionBudget

open scoped BigOperators
namespace CollatzFormal.GeneralG42
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG13 CollatzFormal.GeneralG14 CollatzFormal.GeneralG21
open CollatzFormal.GeneralG23 CollatzFormal.GeneralG25 CollatzFormal.GeneralG41

/-- Exact sum of fiber cardinalities for a map to a finite label space. -/
theorem sum_fiber_cards {α β : Type*} [DecidableEq α] [DecidableEq β]
    (W : Finset α) (I : Finset β) (f : α → β) (hf : ∀ w ∈ W, f w ∈ I) :
    ∑ i ∈ I, ((W.filter (fun w => f w=i)).card:ℝ) = (W.card:ℝ) := by
  classical
  calc
    _ = ∑ i ∈ I, ∑ w ∈ W, (if f w=i then (1:ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_filter]
      simp
    _ = ∑ w ∈ W, ∑ i ∈ I, (if f w=i then (1:ℝ) else 0) := by rw [Finset.sum_comm]
    _ = ∑ _w ∈ W, (1:ℝ) := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [Finset.sum_eq_single (f w)]
      · simp
      · intro j hj hne
        simp [Ne.symm hne]
      · intro hh
        exact False.elim (hh (hf w hw))
    _ = _ := by simp

/-- Uniform per-divisor estimate on *actual* unrestricted words. All selection,
rotation, suffix and fiber-count hypotheses are discharged from the word
constraints. The coefficient c is any nonnegative number satisfying the two
explicit entropy-cost inequalities. No record maps are parameters. -/
theorem integrated_per_divisor (W : Finset (List ℕ)) (r K d : ℕ) (k m c : ℝ)
    (hr : 0 < r) (hd : 0 < d) (hk : 1 < k)
    (hK : (K:ℝ)=(r:ℝ)*k)
    (hm3 : Real.log 3 ≤ m) (hm2 : k*Real.log 2 ≤ m)
    (hc : 0 ≤ c) (hc1 : c*m ≤ entropy k)
    (hc2 : c*Real.log 2 ≤ Real.log k-Real.log (k-1))
    (hw : ∀ w ∈ W, w.length=r ∧ valuationTotal w=K ∧
      (∀ a ∈ w, 0 < a) ∧ d ∣ (signedGap w).natAbs ∧ d ∣ translation w) :
    (W.card:ℝ) ≤ (((r+1:ℕ):ℝ)^2*((K+1:ℕ):ℝ)^2)*
      Real.exp ((r:ℝ)*entropy k-c*(Real.log (d:ℝ)-Real.log (r:ℝ))) := by
  classical
  let U := W.attach
  have hsel : ∀ w : {w // w ∈ W}, ∃ u v z : List ℕ, ∃ a : ℕ, ∃ s : List ℕ,
      w.val=u++v ∧ v++u=z++a::s ∧ translation s < d ∧
      d ∣ (signedGap (v++u)).natAbs ∧ d ∣ translation (v++u) ∧
      0 ≤ (z.length:ℝ)*k-(valuationTotal z:ℝ) ∧
      Real.log (d:ℝ)-Real.log (w.val.length:ℝ) ≤
        ((a::s).length:ℝ)*m+((z.length:ℝ)*k-(valuationTotal z:ℝ))*Real.log 2 := by
    intro w
    obtain ⟨hl,ht,hpos,hgap,hdiv⟩ := hw w.val w.property
    apply selected_record_cost w.val d k m hd (by rw [hl]; exact hr) hpos hgap hdiv
    · rw [hl,ht]; exact hK
    · exact hm3
    · exact hm2
  choose u v z a s H using hsel
  let label : {w // w ∈ W} → ℕ × ℕ × ℕ × ℕ :=
    fun w => ((v w).length,(z w).length,valuationTotal (z w),a w)
  let I := (Finset.range (r+1)).product ((Finset.range (r+1)).product
    ((Finset.range (K+1)).product (Finset.range (K+1))))
  have hlen (w : {w // w ∈ W}) : (v w++u w).length=r := by
    have hl := (hw w.val w.property).1
    rw [(H w).1] at hl
    simp only [List.length_append] at hl ⊢
    omega
  have htot (w : {w // w ∈ W}) : valuationTotal (v w++u w)=K := by
    have ht := (hw w.val w.property).2.1
    rw [(H w).1] at ht
    simp only [valuationTotal_append] at ht ⊢
    omega
  have hrotpos (w : {w // w ∈ W}) : ∀ b ∈ v w++u w, 0 < b := by
    intro b hb
    apply (hw w.val w.property).2.2.1 b
    rw [(H w).1]
    simp only [List.mem_append] at hb ⊢
    tauto
  have hlabel : ∀ w ∈ U, label w ∈ I := by
    intro w _
    have hl := hlen w
    have htotal := htot w
    have hl' := hl
    have ht' := htotal
    rw [(H w).2.1] at hl' ht'
    simp only [List.length_append,List.length_cons] at hl hl'
    simp only [valuationTotal_append,valuationTotal] at ht'
    have hv : (v w).length < r+1 := by omega
    have hz : (z w).length < r+1 := by omega
    have hp : valuationTotal (z w) < K+1 := by omega
    have ha : a w < K+1 := by omega
    change ((v w).length, (z w).length, valuationTotal (z w), a w) ∈
      (Finset.range (r+1)).product ((Finset.range (r+1)).product
        ((Finset.range (K+1)).product (Finset.range (K+1))))
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hv,
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hz,
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp,
          Finset.mem_range.mpr ha⟩⟩⟩
  let B := Real.exp ((r:ℝ)*entropy k-c*(Real.log (d:ℝ)-Real.log (r:ℝ)))
  have hbucket : ∀ i ∈ I, ((U.filter (fun w => label w=i)).card:ℝ) ≤ B := by
    intro i hi
    let F := U.filter (fun w => label w=i)
    let V := F.image z
    have hinj : Set.InjOn z (↑F : Set {w // w ∈ W}) := by
      intro w hw' t ht' he
      have hwl := (Finset.mem_filter.mp hw').2
      have htl := (Finset.mem_filter.mp ht').2
      have hsame := hwl.trans htl.symm
      have hseam : (v w).length=(v t).length := congrArg Prod.fst hsame
      have ha : a w=a t := congrArg (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2) hsame
      have H1 : v w++u w=(z w++[a w])++s w := by rw [(H w).2.1]; simp [List.append_assoc]
      have H2 : v t++u t=(z w++[a w])++s t := by rw [(H t).2.1,he,ha]; simp [List.append_assoc]
      have hp1 : ∀ b ∈ s w, 0 < b := by
        intro b hb; apply hrotpos w b; rw [H1]; simp [hb]
      have hp2 : ∀ b ∈ s t, 0 < b := by
        intro b hb; apply hrotpos t b; rw [H2]; simp [hb]
      have hL : (u w++v w).length=(u t++v t).length := by rw [← (H w).1,← (H t).1,(hw w.val w.property).1,(hw t.val t.property).1]
      have hT : valuationTotal (u w++v w)=valuationTotal (u t++v t) := by rw [← (H w).1,← (H t).1,(hw w.val w.property).2.1,(hw t.val t.property).2.1]
      have hKpos : 0 < valuationTotal ((z w++[a w])++s w) := by
        rw [← H1,htot w]
        have hh := positive_total_ge_length w.val (hw w.val w.property).2.2.1
        rw [(hw w.val w.property).1,(hw w.val w.property).2.1] at hh
        omega
      have hgap : (d:ℤ) ∣ signedGap ((z w++[a w])++s w) := by
        rw [← H1]
        exact (nat_dvd_abs_gap d _).mpr (H w).2.2.2.1
      have hc1' : (d:ℤ) ∣ (translation ((z w++[a w])++s w):ℤ) := by
        rw [← H1]
        exact_mod_cast (H w).2.2.2.2.1
      have hc2' : (d:ℤ) ∣ (translation ((z w++[a w])++s t):ℤ) := by
        rw [← H2]
        exact_mod_cast (H t).2.2.2.2.1
      have eqw := separated_record_injective (u w) (v w) (z w++[a w]) (s w) (s t) (u t) (v t) (d:ℤ)
        hseam H1 H2 hp1 hp2 hL hT hKpos (by exact_mod_cast hd) hgap
        (by exact_mod_cast (H w).2.2.1) (by exact_mod_cast (H t).2.2.1) hc1' hc2'
      apply Subtype.ext
      exact (H w).1.trans (eqw.trans (H t).1.symm)
    have hcard : F.card ≤ V.card := Finset.card_le_card_of_injOn z (fun w hw' => Finset.mem_image.mpr ⟨w,hw',rfl⟩) hinj
    by_cases hF : F.Nonempty
    · obtain ⟨w,hw'⟩ := hF
      let n := (z w).length
      let P := valuationTotal (z w)
      have hV : ∀ p ∈ V, p.length=n ∧ valuationTotal p=P ∧ ∀ b ∈ p, 0 < b := by
        intro p hp
        obtain ⟨t,ht',rfl⟩ := Finset.mem_image.mp hp
        have hsame := (Finset.mem_filter.mp ht').2.trans (Finset.mem_filter.mp hw').2.symm
        refine ⟨congrArg (fun i : ℕ × ℕ × ℕ × ℕ => i.2.1) hsame,congrArg (fun i : ℕ × ℕ × ℕ × ℕ => i.2.2.1) hsame,?_⟩
        intro b hb; apply hrotpos t b; rw [(H t).2.1]; simp [hb]
      have hp := parent_slope_prefix_count V n P k hk hV
      have hsplit : (r:ℝ)=(n:ℝ)+((a w::s w).length:ℝ) := by
        have hl := hlen w
        rw [(H w).2.1,List.length_append] at hl
        exact_mod_cast hl.symm
      have hdel : 0 ≤ (n:ℝ)*k-(P:ℝ) := (H w).2.2.2.2.2.1
      have hcost := (H w).2.2.2.2.2.2
      rw [(hw w.val w.property).1] at hcost
      have hcost' := mul_le_mul_of_nonneg_left hcost hc
      have h1 := mul_le_mul_of_nonneg_right hc1 (show 0 ≤ ((a w::s w).length:ℝ) by positivity)
      have h2 := mul_le_mul_of_nonneg_right hc2 hdel
      have hsplit' := congrArg (fun x : ℝ => x*entropy k) hsplit
      have hE : (n:ℝ)*entropy k-((n:ℝ)*k-(P:ℝ))*(Real.log k-Real.log (k-1)) ≤
          (r:ℝ)*entropy k-c*(Real.log (d:ℝ)-Real.log (r:ℝ)) := by
        dsimp [n,P] at *
        nlinarith only [hcost',h1,h2,hsplit']
      exact (show (F.card:ℝ) ≤ (V.card:ℝ) by exact_mod_cast hcard).trans (hp.trans (Real.exp_le_exp.mpr hE))
    · have he : F=∅ := Finset.not_nonempty_iff_eq_empty.mp hF
      change (F.card:ℝ) ≤ B
      rw [he,Finset.card_empty,Nat.cast_zero]
      exact Real.exp_nonneg _
  have hsum := Finset.sum_le_sum hbucket
  rw [sum_fiber_cards U I label hlabel] at hsum
  simp only [Finset.sum_const,nsmul_eq_mul] at hsum
  have hU : U.card=W.card := by simp [U]
  have hI : I.card=(r+1)*(r+1)*((K+1)*(K+1)) := by
    change ((Finset.range (r+1)).product ((Finset.range (r+1)).product
      ((Finset.range (K+1)).product (Finset.range (K+1))))).card =
        (r+1)*(r+1)*((K+1)*(K+1))
    simp only [Finset.product_eq_sprod, Finset.card_product, Finset.card_range, Nat.mul_assoc]
  rw [hU,hI] at hsum
  push_cast at hsum
  dsimp [B] at hsum
  convert hsum using 1 <;> push_cast <;> ring

end CollatzFormal.GeneralG42

#print axioms CollatzFormal.GeneralG42.sum_fiber_cards
#print axioms CollatzFormal.GeneralG42.integrated_per_divisor
