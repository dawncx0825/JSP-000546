import JSP546.SexticField
import Mathlib.RingTheory.PrincipalIdealDomain

/-! Double clearing of denominators and normalization of the integer coefficients. -/
namespace JSP546.Sextic
open Polynomial NumberField IsLocalization
open scoped nonZeroDivisors

theorem primitive_triple (u b w : ℤ) (hb : ¬2∣b) :
    ∃ c x y z : ℤ, ¬2 ∣ c ∧ u=c*x ∧ b=c*y ∧ w=c*z ∧
      ∃ r s t : ℤ, x*r+y*s+z*t=1 := by
  let g := gcd u b
  let c := gcd g w
  obtain ⟨r,s,hrs⟩ := exists_gcd_eq_mul_add_mul u b
  obtain ⟨p,t,hpt⟩ := exists_gcd_eq_mul_add_mul g w
  have hc : c = (u*r+b*s)*p+w*t := by rw [←hrs]; exact hpt
  obtain ⟨x,hx⟩ := (gcd_dvd_left g w).trans (gcd_dvd_left u b)
  obtain ⟨y,hy⟩ := (gcd_dvd_left g w).trans (gcd_dvd_right u b)
  obtain ⟨z,hz⟩ := gcd_dvd_right g w
  have ho : ¬2∣c := fun h => hb (h.trans ⟨y,hy⟩)
  refine ⟨c,x,y,z,ho,hx,hy,hz,r*p,s*p,t,?_⟩
  apply mul_left_cancel₀ (show c≠0 by omega)
  change u=c*x at hx
  change b=c*y at hy
  change w=c*z at hz
  rw [hx,hy,hz] at hc
  linear_combination -hc

theorem normalized_with_witnesses {T : ℤ[X]} {G H : ℚ[X]}
    (he : F.map (Int.castRingHom ℚ)-G^2=T.map (Int.castRingHom ℚ)*H) :
    ∃ h : 𝓞 K, h≠0 ∧ ∃ G' H' : (𝓞 K)[X],
      C h^2*F.map (Int.castRingHom (𝓞 K))-G'^2=T.map (Int.castRingHom (𝓞 K))*H' := by
  obtain ⟨x,hx,hg⟩ := integerNormalization_spec ℤ⁰ G
  obtain ⟨y,hy,hh⟩ := integerNormalization_spec ℤ⁰ H
  rw [Algebra.smul_def,Polynomial.algebraMap_apply] at hg hh
  let g := C y*integerNormalization ℤ⁰ G
  let t := C (x^2*y)*integerNormalization ℤ⁰ H
  have eq : C (x*y)^2*F-g^2=T*t := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (IsFractionRing.injective ℤ ℚ)
    dsimp only [g,t]
    simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,
      hg,hh,map_mul,map_pow]
    change F.map (algebraMap ℤ ℚ)-G^2=T.map (algebraMap ℤ ℚ)*H at he
    linear_combination (C (algebraMap ℤ ℚ x)*C (algebraMap ℤ ℚ y))^2 * he
  let ι := Int.castRingHom (𝓞 K)
  refine ⟨ι (x*y),?_,g.map ι,t.map ι,?_⟩
  · have hn := mul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hx)
      (mem_nonZeroDivisors_iff_ne_zero.mp hy)
    change ((x*y:ℤ):𝓞 K)≠0
    exact_mod_cast hn
  · have h := congrArg (Polynomial.map ι) eq
    simpa only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C] using h

theorem primitive_over_integers {x y z r s t : ℤ} (he : x*r+y*s+z*t=1) :
    (¬(3∣x ∧ 3∣y ∧ 3∣z)) ∧
    ∀ p : 𝓞 K, Prime p → ¬ C p ∣ (U x y z).map (Int.castRingHom (𝓞 K)) := by
  constructor
  · rintro ⟨hx,hy,hz⟩
    have hd := dvd_add (dvd_add (hx.mul_right r) (hy.mul_right s)) (hz.mul_right t)
    rw [he] at hd
    exact (by decide : ¬(3:ℤ)∣1) hd
  intro p hp h
  rw [C_dvd_iff_dvd_coeff] at h
  have hx := h 2
  have hy := h 1
  have hz := h 0
  norm_num only [coeff_map,U,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,
    ite_true,ite_false,add_zero,zero_add,Int.coe_castRingHom] at hx hy hz
  have hd := dvd_add (dvd_add (hx.mul_right (r:𝓞 K)) (hy.mul_right (s:𝓞 K))) (hz.mul_right (t:𝓞 K))
  apply hp.not_isUnit
  rw [isUnit_iff_dvd_one]
  convert hd using 1
  exact_mod_cast he.symm

#print axioms normalized_with_witnesses
end JSP546.Sextic
