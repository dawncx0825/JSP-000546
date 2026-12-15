import JSP546.SexticDiscr
import Mathlib.Algebra.Polynomial.Taylor

/-! Norms of small generators from translated Eisenstein polynomials. -/
namespace JSP546.Sextic
open Polynomial NumberField Module
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

private lemma norm_shift (x : 𝓞 K) (c : ℤ) (f : ℤ[X]) (hm : f.Monic)
    (hd : f.natDegree = 6) (hi : Irreducible f)
    (hx : aeval ((x:K) + c) f = 0) : Algebra.norm ℤ x = f.eval c := by
  let g := taylor c f
  have hg : g.Monic := by
    rw [Monic,leadingCoeff, show g = taylor c f from rfl,natDegree_taylor,coeff_taylor_natDegree]
    exact hm
  have hg' : Irreducible g := (MulEquiv.irreducible_iff (taylorEquiv c)).mpr hi
  have hp : minpoly ℚ (x:K) = g.map (algebraMap ℤ ℚ) := by
    symm
    apply minpoly.eq_of_irreducible_of_monic _ _ (hg.map _)
    · exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hg.isPrimitive).mp hg'
    · rw [Polynomial.aeval_map_algebraMap]
      unfold g
      rw [taylor_apply,aeval_comp,map_add,aeval_X,aeval_C]
      exact hx
  have hdeg : (minpoly ℚ (x:K)).natDegree = 6 := by
    rw [hp,hg.natDegree_map,show g = taylor c f from rfl,natDegree_taylor,hd]
  have hind : LinearIndependent ℚ (fun i : Fin 6 => (x:K)^i.val) := by
    rw [←hdeg]
    exact linearIndependent_pow _
  let b : PowerBasis ℚ K := {
    gen := (x:K)
    dim := 6
    basis := basisOfLinearIndependentOfCardEqFinrank hind (by rw [Fintype.card_fin,degreeK])
    basis_eq_pow := by intro i; rw [coe_basisOfLinearIndependentOfCardEqFinrank] }
  apply Int.cast_injective (α:=ℚ)
  rw [Algebra.coe_norm_int,show (x:K) = b.gen from rfl,Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
    show b.gen = (x:K) from rfl, hp,coeff_map,show b.dim = 6 from rfl,
    show g = taylor c f from rfl,taylor_coeff_zero]
  norm_num

private def E : ℤ[X] := X^6 - C 9*X^5 + C 36*X^4 - C 63*X^3 + C 63*X^2 - C 36*X + C 21

private theorem Edeg : E.natDegree = 6 := by unfold E; compute_degree!

private theorem Emonic : E.Monic := by
  rw [Monic,leadingCoeff,Edeg]
  norm_num [E,coeff_add,coeff_sub,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul,coeff_X]

private theorem Eirred : Irreducible E := by
  have h3 := (Ideal.span_singleton_prime (by decide : (3:ℤ)≠0)).mpr Int.prime_three
  have he : E.IsEisensteinAt (Ideal.span {(3:ℤ)}) := by
    apply Emonic.isEisensteinAt_of_mem_of_notMem h3.ne_top
    · intro n hn
      rw [Edeg] at hn
      rw [Ideal.mem_span_singleton]
      simp only [E,coeff_add,coeff_sub,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C]
      split_ifs <;> omega
    · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
      norm_num [E,coeff_add,coeff_sub,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul,coeff_X]
  exact he.irreducible h3 Emonic.isPrimitive (by rw [Edeg]; decide)

def genSeven {R : Type*} [CommRing R] (x : R) := 1+x

def genThirteen {R : Type*} [CommRing R] (x : R) := (x^3-1)*(1+x)+x^2

private lemma thirteen_rel {R : Type*} [CommRing R] (x : R) (h : x^6-3*x^3+3=0) :
    let y := genThirteen x + 1
    y^6 - 9*y^5 + 36*y^4 - 63*y^3 + 63*y^2 - 36*y + 21 = 0 := by
  dsimp [genThirteen]
  linear_combination
    (7 + 12*x + 9*x^2 - 26*x^3 - 72*x^4 - 36*x^5 + 86*x^6 + 153*x^7 + 84*x^8 -
    69*x^9 - 156*x^10 - 120*x^11 - 21*x^12 + 54*x^13 + 69*x^14 + 47*x^15 +
    21*x^16 + 6*x^17 + x^18)*h

theorem norms (x : 𝓞 K) (h : x^6-3*x^3+3=0) :
    Algebra.norm ℤ (genSeven x)=7 ∧ Algebra.norm ℤ (genThirteen x)=13 := by
  have h' : (x:K)^6-3*x^3+3=0 := by
    simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero]
      using congrArg (algebraMap (𝓞 K) K) h
  constructor
  · have he : P.eval (-1)=7 := by norm_num [P]
    rw [←he]
    refine norm_shift _ _ _ Pmonic Pdeg Pirred ?_
    have hc : ((genSeven x : 𝓞 K) : K) + ((-1:ℤ):K) = x := by
      simp only [RingOfIntegers.coe_eq_algebraMap,genSeven,map_add,map_one,Int.cast_neg,Int.cast_one]
      ring
    rw [hc]
    simpa only [P,map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C,map_ofNat] using h'
  · have he : E.eval 1=13 := by norm_num [E]
    rw [←he]
    refine norm_shift _ _ _ Emonic Edeg Eirred ?_
    have hc : ((genThirteen x : 𝓞 K) : K) = genThirteen (x:K) := by
      simp only [RingOfIntegers.coe_eq_algebraMap,genThirteen,map_add,map_sub,map_mul,map_pow,map_one]
    rw [hc,Int.cast_one]
    simpa only [E,map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C,map_ofNat] using thirteen_rel (x:K) h'

#print axioms norms
end
end JSP546.Sextic
