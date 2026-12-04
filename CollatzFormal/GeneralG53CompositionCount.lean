import CollatzFormal.GeneralG44ActualGcdBuckets

namespace CollatzFormal.GeneralG53
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG43 CollatzFormal.GeneralG44

/-- Split a positive composition according as its first part is one or larger. -/
def raiseHead : List ℕ → List ℕ
  | [] => []
  | a::w => (a+1)::w

theorem raiseHead_injective : Function.Injective raiseHead := by
  intro v w he
  cases v <;> cases w <;> simp_all [raiseHead]

theorem composition_split (r K : ℕ) :
    fixedWords (r+1) (K+1) =
      ((fixedWords r K).image (List.cons 1)) ∪ ((fixedWords (r+1) K).image raiseHead) := by
  classical
  ext w
  constructor
  · intro hw
    obtain ⟨hl,ht,hp⟩ := (fixedWords_mem _ _ w).mp hw
    cases w with
    | nil => simp at hl
    | cons a v =>
      have hv : ∀ b ∈ v, 0<b := fun b hb => hp b (List.mem_cons_of_mem _ hb)
      have ha : 0<a := hp a (by simp)
      simp only [List.length_cons,valuationTotal] at hl ht
      by_cases h : a=1
      · subst a
        apply Finset.mem_union.mpr
        left
        exact Finset.mem_image.mpr ⟨v,(fixedWords_mem _ _ v).mpr ⟨by omega,by omega,hv⟩,rfl⟩
      · apply Finset.mem_union.mpr
        right
        refine Finset.mem_image.mpr ⟨(a-1)::v, ?_, ?_⟩
        · apply (fixedWords_mem _ _ _).mpr
          refine ⟨by simpa using hl,by simp only [valuationTotal]; omega,?_⟩
          intro b hb
          rcases List.mem_cons.mp hb with he | he
          · omega
          · exact hv b he
        · simp [raiseHead,show a-1+1=a by omega]
  · intro hw
    rcases Finset.mem_union.mp hw with hw | hw
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hl,ht,hp⟩ := (fixedWords_mem _ _ v).mp hv
      apply (fixedWords_mem _ _ _).mpr
      refine ⟨by simp [hl],by simp [valuationTotal,ht,Nat.add_comm],?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with he | he
      · omega
      · exact hp b he
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hl,ht,hp⟩ := (fixedWords_mem _ _ v).mp hv
      cases v with
      | nil => simp at hl
      | cons a v =>
        apply (fixedWords_mem _ _ _).mpr
        refine ⟨by simpa [raiseHead] using hl,?_ ,?_⟩
        · simp only [valuationTotal] at ht
          simp [raiseHead,valuationTotal]
          omega
        · intro b hb
          simp only [raiseHead,List.mem_cons] at hb
          rcases hb with he | he
          · omega
          · exact hp b (List.mem_cons_of_mem _ he)

theorem composition_recurrence (r K : ℕ) :
    (fixedWords (r+1) (K+1)).card = (fixedWords r K).card + (fixedWords (r+1) K).card := by
  classical
  have hd : Disjoint ((fixedWords r K).image (List.cons 1)) ((fixedWords (r+1) K).image raiseHead) := by
    apply Finset.disjoint_left.mpr
    intro w h1 h2
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp h1
    obtain ⟨v,hv,hv'⟩ := Finset.mem_image.mp h2
    obtain ⟨hl,_,hp⟩ := (fixedWords_mem _ _ v).mp hv
    cases v with
    | nil => simp at hl
    | cons a t =>
      have ha := hp a (by simp)
      have he : (1:ℕ)::u=(a+1)::t := hu.trans hv'.symm
      have hh : 1=a+1 := (List.cons.inj he).1
      omega
  rw [composition_split, Finset.card_union_of_disjoint hd]
  have hi : Function.Injective (List.cons (1:ℕ)) := by
    intro a b h
    exact (List.cons.inj h).2
  rw [Finset.card_image_of_injective _ hi, Finset.card_image_of_injective _ raiseHead_injective]

theorem composition_one (K : ℕ) : (fixedWords 1 (K+1)).card=1 := by
  classical
  have he : fixedWords 1 (K+1)=({[K+1]}:Finset (List ℕ)) := by
    ext w
    rw [fixedWords_mem,Finset.mem_singleton]
    constructor
    · rintro ⟨hl,ht,_⟩
      cases w with
      | nil => simp at hl
      | cons a w =>
        have hnil : w=[] := by simpa using hl
        subst w
        simp [valuationTotal] at ht
        simp [ht]
    · rintro rfl
      simp [valuationTotal]
  rw [he]
  simp

theorem composition_diagonal (r : ℕ) : (fixedWords (r+1) (r+1)).card=1 := by
  classical
  have hu : (fixedWords (r+1) (r+1)).card ≤ 1 := equal_length_total_count _ 1
  have hp : List.replicate (r+1) 1 ∈ fixedWords (r+1) (r+1) := by
    apply (fixedWords_mem _ _ _).mpr
    refine ⟨by simp, CollatzFormal.GeneralG09.all_one_total _,?_⟩
    intro a ha
    have he : a=1 := by simpa using ha
    omega
  have hl := Finset.card_pos.mpr ⟨_,hp⟩
  omega

/-- The actual fixed-total word set, not an abstract cardinality function. -/
theorem fixedWords_card_choose (r d : ℕ) :
    (fixedWords (r+1) (r+1+d)).card = (r+d).choose r := by
  induction d generalizing r with
  | zero => simpa using composition_diagonal r
  | succ d ih =>
    induction r with
    | zero => simpa [Nat.add_comm] using composition_one (d+1)
    | succ r ihR =>
      have he : r+1+1+(d+1) = (r+1+1+d)+1 := by omega
      rw [he,composition_recurrence]
      have h1 : (fixedWords (r+1) (r+1+1+d)).card=(r+(d+1)).choose r := by
        rw [show r+1+1+d=r+1+(d+1) by omega]
        exact ihR
      have h2 := ih (r+1)
      rw [h1,h2]
      have hA : r+(d+1)=r+d+1 := by omega
      have hB : r+1+d=r+d+1 := by omega
      have hC : r+1+(d+1)=(r+d+1)+1 := by omega
      rw [hA,hB,hC]
      exact (Nat.choose_succ_succ (r+d+1) r).symm

end CollatzFormal.GeneralG53

#print axioms CollatzFormal.GeneralG53.raiseHead_injective
#print axioms CollatzFormal.GeneralG53.composition_split
#print axioms CollatzFormal.GeneralG53.composition_recurrence
#print axioms CollatzFormal.GeneralG53.composition_one
#print axioms CollatzFormal.GeneralG53.composition_diagonal
#print axioms CollatzFormal.GeneralG53.fixedWords_card_choose
