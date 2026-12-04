import CollatzFormal.GeneralG12ExactCylinders

open scoped BigOperators
namespace CollatzFormal.GeneralG37
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG10 CollatzFormal.GeneralG11 CollatzFormal.GeneralG12

theorem terminal_cylinder (w : List ℕ) (hw : ∀ a ∈ w, 0 < a) :
    ∃ x0 : ℤ, ∀ x : ℤ,
      (∃ n : ℤ, n % 2 = 1 ∧ x % 2 = 1 ∧ Guarded w n x) ↔
      (2*(3:ℤ)^w.length) ∣ x-x0 := by
  obtain ⟨n0,hn0⟩ := cylinder_exists w hw
  obtain ⟨hodd,x0,hxo,hg⟩ := hn0
  refine ⟨x0,fun x => ⟨?_,?_⟩⟩
  · rintro ⟨n,hn,hx,hgx⟩
    have hcy : Cylinder w n := ⟨hn,x,hx,hgx⟩
    have hc : Cylinder w n0 := ⟨hodd,x0,hxo,hg⟩
    obtain ⟨t,ht⟩ := cylinder_difference w n n0 hcy hc
    have he : n = n0+(2:ℤ)^(valuationTotal w+1)*t := by omega
    have hs := guarded_shift w n0 x0 t hg
    rw [← he] at hs
    have heq := guarded_terminal_unique w n x _ hgx hs
    exact ⟨t,by omega⟩
  · rintro ⟨t,ht⟩
    have he : x = x0+2*(3:ℤ)^w.length*t := by omega
    rw [he]
    refine ⟨n0+(2:ℤ)^(valuationTotal w+1)*t,odd_shift n0 t _ hodd,?_,guarded_shift w n0 x0 t hg⟩
    have h : 2*(3:ℤ)^w.length*t = 2*((3:ℤ)^w.length*t) := by ring
    rw [h]
    omega

end CollatzFormal.GeneralG37

#print axioms CollatzFormal.GeneralG37.terminal_cylinder
