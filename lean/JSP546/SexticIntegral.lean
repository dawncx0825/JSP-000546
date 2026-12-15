import JSP546.SexticPair
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

namespace JSP546.Sextic
open Polynomial IsLocalization
open scoped nonZeroDivisors
noncomputable section

abbrev ratCast := algebraMap ℤ ℚ
theorem rc (a : ℤ) : ratCast a = (a:ℚ) := by simp [ratCast]
abbrev red := Int.castRingHom (ZMod 2)

theorem even_poly (P : ℤ[X]) : P.map red = 0 ↔ C (2:ℤ) ∣ P := by
  rw [C_dvd_iff_dvd_coeff]
  constructor
  · intro h i
    have e := congrArg (fun Q : (ZMod 2)[X] => Q.coeff i) h
    simp only [coeff_map,coeff_zero] at e
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp e
  · rintro h
    ext i
    rw [coeff_map,coeff_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (h i)

private theorem integral (P : ℚ[X]) :
    ∃ (T : ℤ) (A : ℤ[X]), T ≠ 0 ∧ A.map ratCast = C (T:ℚ)*P ∧
      A.natDegree ≤ P.natDegree ∧ (2∣T → A.map red ≠ 0) := by
  classical
  let good (n : ℕ) := ∃ (t : ℤ) (A : ℤ[X]), t.natAbs=n ∧ t≠0 ∧ A.map ratCast=C (t:ℚ)*P
  have hex : ∃ n, good n := by
    obtain ⟨t,ht,he⟩ := integerNormalization_spec ℤ⁰ P
    rw [Algebra.smul_def,Polynomial.algebraMap_apply] at he
    exact ⟨_,t,_,rfl,mem_nonZeroDivisors_iff_ne_zero.mp ht,he⟩
  obtain ⟨T,A,ht,hT,hA⟩ := Nat.find_spec hex
  refine ⟨T,A,hT,hA,?_,?_⟩
  · rw [← natDegree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ) A]
    change (A.map ratCast).natDegree ≤ _
    rw [hA]
    exact natDegree_C_mul_le _ _
  · intro h he
    obtain ⟨t,ht'⟩ := h
    obtain ⟨B,hB⟩ := (even_poly A).mp he
    rw [hB,ht',Polynomial.map_mul,Polynomial.map_C] at hA
    have he' : B.map ratCast=C (t:ℚ)*P := by
      push_cast at hA
      rw [map_mul,mul_assoc] at hA
      apply mul_left_cancel₀ (show C (2:ℚ) ≠ 0 by simp)
      exact hA
    have hle := Nat.find_min' hex (show good t.natAbs from ⟨t,B,rfl,by omega,he'⟩)
    omega

private theorem primB (B : ℚ[X]) (hb : B ≠ 0) :
    ∃ (s : ℚ) (Q : ℤ[X]), s≠0 ∧ Q.map ratCast=C s*B ∧
      Q.natDegree ≤ B.natDegree ∧ Q.map red ≠ 0 := by
  obtain ⟨t,P,ht,hP,hd,_⟩ := integral B
  have ht' : (t:ℚ) ≠ 0 := by exact_mod_cast ht
  have hp : P ≠ 0 := by
    intro e
    rw [e,Polynomial.map_zero] at hP
    exact (mul_ne_zero (by simpa) hb) hP.symm
  have he : (P.content:ℚ) ≠ 0 := by exact_mod_cast (mt Polynomial.content_eq_zero_iff.mp hp)
  refine ⟨t/P.content,P.primPart,div_ne_zero ht' he,?_,?_,?_⟩
  · apply mul_left_cancel₀ (show C (P.content:ℚ) ≠ 0 by simpa using he)
    rw [← mul_assoc,← map_mul,mul_div_cancel₀ _ he,← hP]
    simpa only [Polynomial.map_mul, Polynomial.map_C, rc] using
      congrArg (Polynomial.map ratCast) P.eq_C_content_mul_primPart.symm
  · rwa [Polynomial.natDegree_primPart]
  · intro e
    have hu := P.isPrimitive_primPart 2 ((even_poly _).mp e)
    exact (by decide : ¬ (2:ℤ) ∣ 1) hu.dvd

set_option maxHeartbeats 1400000 in
theorem integral_pair {A B : ℚ[X]} {u b w : ℤ} {c t : ℚ}
    (hh : Pair (Uq u b w) c A B (t^2)) :
    ∃ (G Q : ℤ[X]) (m n T : ℤ), G.natDegree ≤ 3 ∧ Q.natDegree ≤ 2 ∧
      Q.map red ≠ 0 ∧ (2 ∣ T → G.map red ≠ 0) ∧ (2 ∣ n → ¬2 ∣ m) ∧
      C n*(G^2-C (T^2)*F)=C m * U u b w * Q^2 := by
  have ht : t ≠ 0 := by intro e; exact hh.l_ne (by simp [e])
  obtain ⟨s,Q,hs,hQ,hQd,hQ2⟩ := primB B hh.B_ne
  obtain ⟨T,G,hT,hG,hGd,hG2⟩ := integral (C t⁻¹*A)
  let r := (T:ℚ)^2*t⁻¹^2*c/s^2
  refine ⟨G,Q,r.num,r.den,T,hGd.trans ((natDegree_C_mul_le _ _).trans hh.A_deg),
    hQd.trans hh.B_deg,hQ2,hG2,?_,?_⟩
  · intro hn hm
    have hd : 2 ∣ r.den := by exact_mod_cast hn
    have hm' : 2 ∣ r.num.natAbs := Int.natAbs_dvd_natAbs.mpr hm
    exact Nat.prime_two.not_dvd_one (r.reduced.gcd_eq_one ▸ Nat.dvd_gcd hm' hd)
  · apply Polynomial.map_injective ratCast (IsFractionRing.injective ℤ ℚ)
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_C,
      hG,hQ,rc,Int.cast_pow,Int.cast_natCast]
    have hnum := (div_eq_iff (show (r.den:ℚ) ≠ 0 by exact_mod_cast r.den_nz)).mp r.num_div_den
    change C (r.den:ℚ)*((C (T:ℚ)*(C t⁻¹*A))^2-C ((T:ℚ)^2)*Fq) =
      C (r.num:ℚ)*Uq u b w*(C s*B)^2
    rw [hnum]
    have hs' : r*s^2=(T:ℚ)^2*t⁻¹^2*c := div_mul_cancel₀ _ (pow_ne_zero _ hs)
    have hcs := congrArg (C : ℚ →+* ℚ[X]) hs'
    have hct : C t⁻¹ * C t = (1:ℚ[X]) := by rw [← map_mul,inv_mul_cancel₀ ht,map_one]
    simp only [map_mul,map_pow] at hcs
    rw [map_mul, map_pow]
    have he := hh.eqn
    rw [map_pow] at he
    linear_combination (C (r.den:ℚ)*C (T:ℚ)^2*C t⁻¹^2)*he -
      (C (r.den:ℚ)*Uq u b w*B^2)*hcs +
      (C (r.den:ℚ)*C (T:ℚ)^2*Fq*(C t⁻¹*C t+1))*hct
end
end JSP546.Sextic
