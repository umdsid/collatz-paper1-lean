import CollatzFormal.GeneralG11SignedShift

namespace CollatzFormal.GeneralG12
open CollatzFormal.GeneralG01 CollatzFormal.GeneralG10 CollatzFormal.GeneralG11

/-- Construct a signed odd realization of every finite positive valuation word. -/
theorem cylinder_exists (w : List ℕ) (hw : ∀ a ∈ w, 0 < a) :
    ∃ n : ℤ, Cylinder w n := by
  induction w with
  | nil => exact ⟨1,by norm_num [Cylinder, Guarded]⟩
  | cons a w ih =>
    have ha : 0 < a := hw a (by simp)
    obtain ⟨n0,hn0⟩ := ih (fun j hj => hw j (List.mem_cons_of_mem _ hj))
    let P : ℤ := (2:ℤ)^(a+(valuationTotal w+1))
    obtain ⟨z,hz⟩ := two_power_square_mod_three (a+(valuationTotal w+1))
    change P*P = 1+3*z at hz
    let t : ℤ := P*(1-(2:ℤ)^a*n0)
    let m : ℤ := n0+(2:ℤ)^(valuationTotal w+1)*t
    let n : ℤ := z*(1-(2:ℤ)^a*n0)
    have hstep : 3*n+1 = (2:ℤ)^a*m := by
      have hP : (2:ℤ)^a*(2:ℤ)^(valuationTotal w+1) = P := by simp [P,pow_add]
      calc
        3*n+1 = (2:ℤ)^a*n0+(1+3*z)*(1-(2:ℤ)^a*n0) := by dsimp [n]; ring
        _ = (2:ℤ)^a*n0+P*P*(1-(2:ℤ)^a*n0) := by rw [hz]
        _ = (2:ℤ)^a*n0+((2:ℤ)^a*(2:ℤ)^(valuationTotal w+1))*P*(1-(2:ℤ)^a*n0) := by rw [hP]
        _ = (2:ℤ)^a*m := by change _ = (2:ℤ)^a*(n0+(2:ℤ)^(valuationTotal w+1)*(P*(1-(2:ℤ)^a*n0))); ring
    obtain ⟨hm,x,hx,hg⟩ := cylinder_shift w n0 t hn0
    refine ⟨n,step_start_odd a n m ha hstep,x,hx,?_⟩
    exact ⟨ha,m,hm,hstep,hg⟩

/-- Cancel an arbitrary power of three from a power-of-two divisibility. -/
theorem cancel_three_power (k r : ℕ) (x : ℤ)
    (hd : (2:ℤ)^k ∣ (3:ℤ)^r*x) : (2:ℤ)^k ∣ x := by
  induction r with
  | zero => simpa using hd
  | succ r ih =>
    obtain ⟨c,hc⟩ := hd
    obtain ⟨z,hz⟩ := two_power_square_mod_three k
    have he : 3*((3:ℤ)^r*x) = (2:ℤ)^k*c := by
      calc
        _ = (3:ℤ)^(r+1)*x := by rw [pow_succ]; ring
        _ = _ := hc
    apply ih
    refine ⟨(2:ℤ)^k*((3:ℤ)^r*x)-z*c,?_⟩
    calc
      (3:ℤ)^r*x = ((2:ℤ)^k*(2:ℤ)^k)*((3:ℤ)^r*x)-z*(3*((3:ℤ)^r*x)) := by rw [hz]; ring
      _ = _ := by rw [he]; ring

theorem cylinder_difference (w : List ℕ) (n m : ℤ)
    (hn : Cylinder w n) (hm : Cylinder w m) :
    (2:ℤ)^(valuationTotal w+1) ∣ n-m := by
  obtain ⟨_,x,hx,hgx⟩ := hn
  obtain ⟨_,y,hy,hgy⟩ := hm
  have hx' := guarded_affine w n x hgx
  have hy' := guarded_affine w m y hgy
  have hxy : x-y = 2*((x-y)/2) := by omega
  apply cancel_three_power _ w.length
  refine ⟨(x-y)/2,?_⟩
  calc
    (3:ℤ)^w.length*(n-m) = (2:ℤ)^(valuationTotal w)*(x-y) := by nlinarith only [hx',hy']
    _ = (2:ℤ)^(valuationTotal w)*(2*((x-y)/2)) := congrArg (fun z : ℤ => (2:ℤ)^(valuationTotal w)*z) hxy
    _ = _ := by rw [pow_succ]; ring

/-- Exact signed guarded cylinder: no finite-alphabet restriction. -/
theorem exact_cylinder (w : List ℕ) (hw : ∀ a ∈ w, 0 < a) :
    ∃ n : ℤ, ∀ m : ℤ, Cylinder w m ↔ (2:ℤ)^(valuationTotal w+1) ∣ m-n := by
  obtain ⟨n,hn⟩ := cylinder_exists w hw
  refine ⟨n,fun m => ⟨fun hm => cylinder_difference w m n hm hn,?_⟩⟩
  rintro ⟨t,ht⟩
  have he : m = n+(2:ℤ)^(valuationTotal w+1)*t := by omega
  rw [he]
  exact cylinder_shift w n t hn

end CollatzFormal.GeneralG12

#print axioms CollatzFormal.GeneralG12.cylinder_exists
#print axioms CollatzFormal.GeneralG12.cancel_three_power
#print axioms CollatzFormal.GeneralG12.cylinder_difference
#print axioms CollatzFormal.GeneralG12.exact_cylinder
