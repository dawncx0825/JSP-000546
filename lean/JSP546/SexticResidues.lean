import JSP546.SexticField
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-! Distinguish four residue directions without enumerating the residue field. -/
namespace JSP546.Sextic
open NumberField
noncomputable section

section
variable {L : Type*} [CommRing L] [IsDomain L]

omit [IsDomain L] in
private theorem char_fourth (h2 : (2:L)=0) (x y : L) : (x+y)^4=x^4+y^4 := by
  linear_combination (2*x^3*y+3*x^2*y^2+2*x*y^3)*h2

private theorem four_zero (h2 : (2:L)=0) {t a b c d : L} (ht : t^6-3*t^3+3=0)
    (ha : a^2=a) (hb : b^2=b) (hc : c^2=c) (hd : d^2=d)
    (h : a+b*t+c*t^2+d*t^4=0) : a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  let z := t^3
  have hz : z^2+z+1=0 := by dsimp [z]; linear_combination ht+(2*t^3-1)*h2
  have htn : t≠0 := by
    intro he
    simp [z,he] at hz
  have hz3 : z^3=1 := by linear_combination (z-1)*hz
  have hz4 : z^4=z := by linear_combination z*hz3
  let B := b+d*z
  have i4 {x : L} (e : x^2=x) : x^4=x := by rw [show x^4=(x^2)^2 by ring,e,e]
  have hB : B^4=B := by
    unfold B
    rw [char_fourth h2,mul_pow,hz4,i4 hb,i4 hd]
  have ht4 : t^4=t*z := by unfold z; ring
  have e : a+B*t+c*t^2=0 := by dsimp [B,z]; linear_combination h
  have e1 : a+B*t*z+c*t^2*z^2=0 := by
    have e' := congrArg (fun x => x^4) e
    simp only [char_fourth h2,mul_pow,i4 ha,i4 hc,hB,zero_pow (by decide : 4≠0)] at e'
    rw [show (t^2)^4=(t^4)^2 by ring,ht4] at e'
    linear_combination e'
  have e2 : a+B*t*z^2+c*t^2*z=0 := by
    have e' := congrArg (fun x => x^4) e1
    simp only [char_fourth h2,mul_pow,i4 ha,i4 hc,hB,hz4,zero_pow (by decide : 4≠0)] at e'
    rw [show (t^2)^4=(t^4)^2 by ring,ht4,show (z^2)^4=(z^4)^2 by ring,hz4] at e'
    linear_combination e'-c*t^2*z*hz3
  have a0 : a=0 := by
    linear_combination e+e1+e2-(B*t+c*t^2)*hz-a*h2
  have c0 : c=0 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 htn)
    linear_combination z*e-e1+c*t^2*hz-(z-1)*a0-c*t^2*z*h2
  have B0 : B=0 := by
    apply mul_right_cancel₀ htn
    linear_combination e-a0-t^2*c0
  change b+d*z=0 at B0
  have d0 : d=0 := by
    linear_combination (1-b-d*z)*B0+hb+z^2*hd+d*hz-d*z*(1-b)*h2
  exact ⟨a0,by rw [d0,zero_mul,add_zero] at B0; exact B0,c0,d0⟩

end

theorem four_independent (hp : Prime (2:𝓞 K)) (a b c d : ℤ)
    (h : (2:𝓞 K) ∣ a+b*beta+c*beta^2+d*beta^4) :
    (2:ℤ) ∣ a ∧ (2:ℤ) ∣ b ∧ (2:ℤ) ∣ c ∧ (2:ℤ) ∣ d := by
  let I := Ideal.span {(2:𝓞 K)}
  let _ : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let ι := Ideal.Quotient.mk I
  have h2 : (2:𝓞 K ⧸ I) = 0 := by
    rw [← map_ofNat ι 2]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
  have even (x : ℤ) (hx : 2 ∣ x) : (x:𝓞 K ⧸ I)=0 := by
    obtain ⟨y,hy⟩ := hx
    rw [hy,Int.cast_mul,Int.cast_ofNat,h2,zero_mul]
  have odd (x : ℤ) (hx : ¬2 ∣ x) : (x:𝓞 K ⧸ I)=1 := by
    have hz := even (x-1) (by omega)
    rwa [Int.cast_sub,Int.cast_one,sub_eq_zero] at hz
  have id (x : ℤ) : (x:𝓞 K ⧸ I)^2=x := by
    by_cases hh : 2∣x
    · rw [even x hh]; simp
    rw [odd x hh]; simp
  have cv (x : ℤ) (hx : (x:𝓞 K ⧸ I)=0) : 2∣x := by
    by_contra hn
    exact one_ne_zero ((odd x hn).symm.trans hx)
  have ht := congrArg ι Pbeta
  simp only [map_sub,map_add,map_mul,map_pow,map_ofNat,map_zero] at ht
  have he : ι (a+b*beta+c*beta^2+d*beta^4) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h)
  simp only [map_add,map_mul,map_pow,map_intCast] at he
  obtain ⟨ha,hb,hc,hd⟩ := four_zero h2 ht (id a) (id b) (id c) (id d) he
  exact ⟨cv a ha,cv b hb,cv c hc,cv d hd⟩

#print axioms four_independent
end
end JSP546.Sextic
