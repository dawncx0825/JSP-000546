import JSP546.SexticIntegral
import JSP546.SexticMod
import JSP546.SexticSign
import JSP546.SexticLinear

namespace JSP546.Sextic
open Polynomial
noncomputable section

private theorem coeff_form (G Q : ℤ[X]) (hg : G.natDegree ≤ 3) (hq : Q.natDegree ≤ 2)
    (h : Q.map red = X) :
    ∃ a d e f p q r : ℤ, G=cubic a d e f ∧ Q=U p q r ∧ 2∣p ∧ ¬2∣q ∧ 2∣r := by
  refine ⟨G.coeff 3,G.coeff 2,G.coeff 1,G.coeff 0,Q.coeff 2,Q.coeff 1,Q.coeff 0,?_,?_,?_⟩
  · have hh := G.as_sum_range_C_mul_X_pow' (show G.natDegree < 4 by omega)
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one] at hh
    unfold cubic
    linear_combination hh
  · have hh := Q.as_sum_range_C_mul_X_pow' (show Q.natDegree < 3 by omega)
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one] at hh
    unfold U
    linear_combination hh
  · have hh (i : ℕ) : red (Q.coeff i) = if 1=i then 1 else 0 := by
      rw [← coeff_map,h,coeff_X]
    refine ⟨(red_zero _).mp (hh 2),?_,(red_zero _).mp (hh 0)⟩
    intro h'
    have h1 := hh 1
    rw [(red_zero _).mpr h'] at h1
    exact zero_ne_one h1

private theorem gives_square {u b w p q r m T : ℤ} {G : ℤ[X]}
    (ht : ¬2∣T) (hp : 2∣p) (hq : ¬2∣q) (hr : 2∣r)
    (he : G^2-C (T^2)*F = C m * U u b w * (U p q r)^2) : Admissible p q r := by
  let t : ℚ[X] := C (T:ℚ)
  have ht' : t ≠ 0 := by
    unfold t
    simp [show T≠0 by omega]
  have e := congrArg (Polynomial.map (Int.castRingHom ℚ)) he
  simp only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_C,
    map_pow] at e
  let s : ℚ[X] := C (T:ℚ)⁻¹
  have hst : s*t=1 := by
    unfold s t
    rw [← map_mul,inv_mul_cancel₀ (by exact_mod_cast (show T≠0 by omega)), map_one]
  let g := G.map (Int.castRingHom ℚ)
  let v := C (m:ℚ)*Uq u b w
  change g^2-t^2*Fq=v*(Uq p q r)^2 at e
  refine ⟨hp,hq,hr,s*g,-s^2*v*Uq p q r,?_⟩
  change Fq - (s*g)^2 = Uq p q r * (-s^2*v*Uq p q r)
  linear_combination -s^2 * e - Fq*(s*t+1)*hst

theorem half_of_rationalHalf (hh : RationalHalf) : Half := by
  intro u b w had hw
  obtain ⟨c,A,B,_,h,t,rfl⟩ := hh u b w had hw
  obtain ⟨G,Q,m,n,T,hg,hq,hQ,hG,hm,he⟩ := integral_pair h
  obtain ⟨hn,hT,hm',hQ'⟩ := parity had.1 had.2.1 had.2.2.1 hQ hG hm he
  obtain ⟨a,d,e,f,p,q,r,rfl,rfl,hp,hq',hr⟩ := coeff_form G Q hg hq hQ'
  have hT' : ¬2 ∣ n*T := mt Int.prime_two.dvd_mul.mp (not_or.mpr ⟨hn,hT⟩)
  have eq : (cubic (n*a) (n*d) (n*e) (n*f))^2-C ((n*T)^2)*F =
      C (n*m)*U u b w*(U p q r)^2 := by
    have H : cubic (n*a) (n*d) (n*e) (n*f) = C n*cubic a d e f := by
      simp only [cubic,map_mul]
      ring
    rw [H,map_pow,map_mul,map_mul]
    rw [map_pow] at he
    linear_combination C n * he
  exact ⟨p,q,r,n*a,n*d,n*e,n*f,n*m,n*T,gives_square hT' hp hq' hr eq,
    mt Int.prime_two.dvd_mul.mp (not_or.mpr ⟨hn,hm'⟩),hT',eq⟩

theorem half_of_split (h : Split) : Half :=
  half_of_rationalHalf (rationalHalf_of_candidates (candidates_of_split h))

#print axioms half_of_split
end
end JSP546.Sextic
