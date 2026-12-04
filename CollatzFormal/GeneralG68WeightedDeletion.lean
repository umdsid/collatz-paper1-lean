import CollatzFormal.GeneralG67UniformGapLoss

open scoped BigOperators
namespace CollatzFormal.GeneralG68
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG13 CollatzFormal.GeneralG14 CollatzFormal.GeneralG21
open CollatzFormal.GeneralG23 CollatzFormal.GeneralG24 CollatzFormal.GeneralG25 CollatzFormal.GeneralG41
open CollatzFormal.GeneralG42 CollatzFormal.GeneralG60 CollatzFormal.GeneralG64

/-- Actual record fibers with retained-prefix valuation cost. D is the
multiplier gap when this is applied to gcd buckets. -/
theorem weighted_per_divisor (W : Finset (List ℕ)) (r K d D : ℕ) (k beta u : ℝ)
    (hr : 0 < r) (hd : 0 < d) (hk : 1 < k)
    (hK : (K:ℝ)=(r:ℝ)*k) (hm3 : Real.log 3 ≤ k*Real.log 2)
    (hb : 0 < beta) (hu : 0 ≤ u)
    (hw : ∀ w ∈ W, w.length=r ∧ valuationTotal w=K ∧
      (∀ a ∈ w, 0 < a) ∧ d ∣ (signedGap w).natAbs ∧ d ∣ translation w) :
    (W.card:ℝ)*Real.exp (-beta*(K:ℝ)*Real.log 2-u*Real.log (D:ℝ)+u*Real.log (d:ℝ)) ≤
      (((r+1:ℕ):ℝ)^2*((K+1:ℕ):ℝ)^2)*
        Real.exp ((r:ℝ)*max (-beta*Real.log 2) (Real.log (geom (beta+u)))+
          u*((K:ℝ)*Real.log 2-Real.log (D:ℝ)+Real.log (r:ℝ))) := by
  classical
  let U := W.attach
  have hsel : ∀ w : {w // w ∈ W}, ∃ u v z : List ℕ, ∃ a : ℕ, ∃ s : List ℕ,
      w.val=u++v ∧ v++u=z++a::s ∧ translation s < d ∧
      d ∣ (signedGap (v++u)).natAbs ∧ d ∣ translation (v++u) ∧
      0 ≤ (z.length:ℝ)*k-(valuationTotal z:ℝ) ∧
      Real.log (d:ℝ)-Real.log (w.val.length:ℝ) ≤
        ((a::s).length:ℝ)*(k*Real.log 2)+((z.length:ℝ)*k-(valuationTotal z:ℝ))*Real.log 2 := by
    intro w
    obtain ⟨hl,ht,hpos,hgap,hdiv⟩ := hw w.val w.property
    apply selected_record_cost w.val d k (k*Real.log 2) hd (by rw [hl]; exact hr) hpos hgap hdiv
    · rw [hl,ht]; exact hK
    · exact hm3
    · exact le_refl _
  choose pref v z a s H using hsel
  let label : {w // w ∈ W} → ℕ × ℕ × ℕ × ℕ :=
    fun w => ((v w).length,(z w).length,valuationTotal (z w),a w)
  let I := (Finset.range (r+1)).product ((Finset.range (r+1)).product
    ((Finset.range (K+1)).product (Finset.range (K+1))))
  have hlen (w : {w // w ∈ W}) : (v w++pref w).length=r := by
    have hl := (hw w.val w.property).1
    rw [(H w).1] at hl
    simp only [List.length_append] at hl ⊢
    omega
  have htot (w : {w // w ∈ W}) : valuationTotal (v w++pref w)=K := by
    have ht := (hw w.val w.property).2.1
    rw [(H w).1] at ht
    simp only [valuationTotal_append] at ht ⊢
    omega
  have hrotpos (w : {w // w ∈ W}) : ∀ b ∈ v w++pref w, 0 < b := by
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
  let E := Real.exp (-beta*(K:ℝ)*Real.log 2-u*Real.log (D:ℝ)+u*Real.log (d:ℝ))
  let B := Real.exp ((r:ℝ)*max (-beta*Real.log 2) (Real.log (geom (beta+u))) +
    u*((K:ℝ)*Real.log 2-Real.log (D:ℝ)+Real.log (r:ℝ)))
  have hbucket : ∀ i ∈ I, ((U.filter (fun w => label w=i)).card:ℝ)*E ≤ B := by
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
      have H1 : v w++pref w=(z w++[a w])++s w := by rw [(H w).2.1]; simp [List.append_assoc]
      have H2 : v t++pref t=(z w++[a w])++s t := by rw [(H t).2.1,he,ha]; simp [List.append_assoc]
      have hp1 : ∀ b ∈ s w, 0 < b := by
        intro b hb; apply hrotpos w b; rw [H1]; simp [hb]
      have hp2 : ∀ b ∈ s t, 0 < b := by
        intro b hb; apply hrotpos t b; rw [H2]; simp [hb]
      have hL : (pref w++v w).length=(pref t++v t).length := by rw [← (H w).1,← (H t).1,(hw w.val w.property).1,(hw t.val t.property).1]
      have hT : valuationTotal (pref w++v w)=valuationTotal (pref t++v t) := by rw [← (H w).1,← (H t).1,(hw w.val w.property).2.1,(hw t.val t.property).2.1]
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
      have eqw := separated_record_injective (pref w) (v w) (z w++[a w]) (s w) (s t) (pref t) (v t) (d:ℤ)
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
      let q := Real.exp (-(beta+u)*Real.log 2)
      have hq : 0 < q := Real.exp_pos _
      have hq1 : q < 1 := geom_q_lt_one (beta+u) (by linarith)
      have hprefix := fixed_total_full_count V n P q hq.le hq1 hV
      have hcard' : (F.card:ℝ) ≤ (V.card:ℝ) := by exact_mod_cast hcard
      have hweighted := (mul_le_mul_of_nonneg_right hcard' (pow_nonneg hq.le P)).trans hprefix
      have hsplit : (r:ℝ)=(n:ℝ)+((a w::s w).length:ℝ) := by
        have hl := hlen w
        rw [(H w).2.1,List.length_append] at hl
        exact_mod_cast hl.symm
      have htot' : (K:ℝ)=(P:ℝ)+(valuationTotal (a w::s w):ℝ) := by
        have h := htot w
        rw [(H w).2.1,valuationTotal_append] at h
        exact_mod_cast h.symm
      have hspos : ∀ b ∈ a w::s w, 0 < b := by
        intro b hb
        apply hrotpos w b
        rw [(H w).2.1]
        exact List.mem_append.mpr (Or.inr hb)
      have hlen' : ((a w::s w).length:ℝ) ≤ (valuationTotal (a w::s w):ℝ) := by
        exact_mod_cast positive_total_ge_length _ hspos
      have hcost := (H w).2.2.2.2.2.2
      rw [(hw w.val w.property).1] at hcost
      change Real.log (d:ℝ)-Real.log (r:ℝ) ≤
        ((a w::s w).length:ℝ)*(k*Real.log 2)+((n:ℝ)*k-(P:ℝ))*Real.log 2 at hcost
      have hmul := congrArg (fun x : ℝ => x*k*Real.log 2) hsplit
      have hcross : (P:ℝ)*Real.log 2 ≤ (K:ℝ)*Real.log 2-Real.log (d:ℝ)+Real.log (r:ℝ) := by
        nlinarith only [hcost,hmul,congrArg (fun x : ℝ => x*Real.log 2) hK]
      have hbeta := mul_le_mul_of_nonneg_right (show (P:ℝ)+(r:ℝ)-(n:ℝ) ≤ (K:ℝ) by linarith only [htot',hlen',hsplit])
        (mul_nonneg hb.le (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)))
      have huc := mul_le_mul_of_nonneg_left hcross hu
      let A := max (-beta*Real.log 2) (Real.log (geom (beta+u)))
      have h1 := mul_le_mul_of_nonneg_left (le_max_left (-beta*Real.log 2) (Real.log (geom (beta+u)))) (show 0 ≤ (r:ℝ)-(n:ℝ) by linarith only [hsplit,show 0 ≤ ((a w::s w).length:ℝ) by positivity])
      have h2 := mul_le_mul_of_nonneg_left (le_max_right (-beta*Real.log 2) (Real.log (geom (beta+u)))) (show 0 ≤ (n:ℝ) by positivity)
      have he : (n:ℝ)*Real.log (geom (beta+u))+(beta+u)*Real.log 2*(P:ℝ)-beta*(K:ℝ)*Real.log 2-u*Real.log (D:ℝ)+u*Real.log (d:ℝ) ≤
          (r:ℝ)*A+u*((K:ℝ)*Real.log 2-Real.log (D:ℝ)+Real.log (r:ℝ)) := by
        dsimp [A]
        nlinarith only [hbeta,huc,h1,h2]
      have hG : 0 < geom (beta+u) := geom_pos _ (by linarith)
      have hqpow : q^P=Real.exp (-(beta+u)*Real.log 2*(P:ℝ)) := (exp_nat_weight _ _).symm
      have hGpow : (q/(1-q))^n=Real.exp ((n:ℝ)*Real.log (geom (beta+u))) := by
        change (geom (beta+u))^n= _
        rw [mul_comm (n:ℝ),exp_nat_weight,Real.exp_log hG]
      rw [hqpow,hGpow] at hweighted
      have hw' := mul_le_mul_of_nonneg_right hweighted (Real.exp_nonneg ((beta+u)*Real.log 2*(P:ℝ)))
      rw [mul_assoc,← Real.exp_add,show -(beta+u)*Real.log 2*(P:ℝ)+(beta+u)*Real.log 2*(P:ℝ)=0 by ring,Real.exp_zero,mul_one,← Real.exp_add] at hw'
      change (F.card:ℝ)*E ≤ B
      calc
        _ ≤ Real.exp ((n:ℝ)*Real.log (geom (beta+u))+(beta+u)*Real.log 2*(P:ℝ))*E := mul_le_mul_of_nonneg_right hw' (Real.exp_nonneg _)
        _ ≤ _ := by
          dsimp [E,B]
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          linarith only [he]
    · have he : F=∅ := Finset.not_nonempty_iff_eq_empty.mp hF
      change (F.card:ℝ)*E ≤ B
      rw [he,Finset.card_empty,Nat.cast_zero,zero_mul]
      exact Real.exp_nonneg _
  have hsum := Finset.sum_le_sum hbucket
  rw [← Finset.sum_mul,sum_fiber_cards U I label hlabel] at hsum
  simp only [Finset.sum_const,nsmul_eq_mul] at hsum
  have hU : U.card=W.card := by simp [U]
  have hI : I.card=(r+1)*(r+1)*((K+1)*(K+1)) := by
    change ((Finset.range (r+1)).product ((Finset.range (r+1)).product
      ((Finset.range (K+1)).product (Finset.range (K+1))))).card =
        (r+1)*(r+1)*((K+1)*(K+1))
    simp only [Finset.product_eq_sprod,Finset.card_product,Finset.card_range,Nat.mul_assoc]
  rw [hU,hI] at hsum
  push_cast at hsum
  dsimp [B,E] at hsum
  convert hsum using 1 <;> push_cast <;> ring

end CollatzFormal.GeneralG68

#print axioms CollatzFormal.GeneralG68.weighted_per_divisor
