import JSP546.SexticDefs
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Tower
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

namespace JSP546.Sextic
open Polynomial NumberField
noncomputable section

def P : ℤ[X] := X^6 - C 3 * X^3 + C 3

def Pq : ℚ[X] := P.map (Int.castRingHom ℚ)

theorem Pdeg : P.natDegree = 6 := by unfold P; compute_degree!
theorem Pmonic : P.Monic := by
  rw [Monic,leadingCoeff,Pdeg]
  norm_num only [P,coeff_add,coeff_sub,coeff_X_pow,coeff_C_mul_X_pow,coeff_C,
    ite_true,ite_false,sub_zero,add_zero]

theorem Peisenstein : P.IsEisensteinAt (Ideal.span {(3:ℤ)}) := by
  apply Pmonic.isEisensteinAt_of_mem_of_notMem
  · exact ((Ideal.span_singleton_prime (by decide : (3:ℤ)≠0)).mpr Int.prime_three).ne_top
  · intro n hn
    rw [Pdeg] at hn
    rw [Ideal.mem_span_singleton,P,coeff_add,coeff_sub,coeff_X_pow,coeff_C_mul_X_pow,coeff_C]
    split_ifs <;> omega
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,P,coeff_add,coeff_sub,coeff_X_pow,
      coeff_C_mul_X_pow,coeff_C]
    decide

theorem Pirred : Irreducible P := Peisenstein.irreducible
  ((Ideal.span_singleton_prime (by decide : (3:ℤ)≠0)).mpr Int.prime_three)
  Pmonic.isPrimitive (by rw [Pdeg]; decide)

theorem Pqirred : Irreducible Pq :=
  (IsPrimitive.Int.irreducible_iff_irreducible_map_cast Pmonic.isPrimitive).mp Pirred

instance instIrrPq : Fact (Irreducible Pq) := ⟨Pqirred⟩

abbrev K := AdjoinRoot Pq

def β : K := AdjoinRoot.root Pq
def α : K := β^2

theorem Pβ : aeval β P = 0 := by
  rw [← Polynomial.aeval_map_algebraMap ℚ]
  change aeval (AdjoinRoot.root Pq) Pq = 0
  exact (AdjoinRoot.aeval_eq (f:=Pq) Pq).trans AdjoinRoot.mk_self

def beta : 𝓞 K := ⟨β,P,Pmonic,Pβ⟩
def alpha : 𝓞 K := beta^2

@[simp] theorem beta_coe : (beta : K) = β := rfl
@[simp] theorem alpha_coe : (alpha : K) = α := by
  rw [alpha,RingOfIntegers.coe_eq_algebraMap,map_pow]; rfl

theorem Pbeta : beta^6-3*beta^3+3=0 := by
  apply RingOfIntegers.ext
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero]
  change β^6-3*β^3+3=0
  simpa only [P,map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C,map_ofNat] using Pβ

theorem Falpha : aeval alpha F=0 := by
  simp only [F,map_add,map_sub,map_mul,map_pow,aeval_X,map_ofNat,alpha]
  linear_combination (beta^6+3*beta^3+3)*Pbeta

theorem Fα : aeval α F=0 := by
  rw [← alpha_coe,RingOfIntegers.coe_eq_algebraMap,aeval_algebraMap_apply,Falpha,map_zero]

def Split : Prop := ∀ u b w : ℤ, Admissible u b w → 4∣w →
  ∃ (r : K) (c : ℚ), c ≠ 0 ∧ r^2 = algebraMap ℚ K c * aeval α (U u b w)

def UnitSquare : Prop := ∀ u b w : ℤ, Admissible u b w →
  ∃ (r : 𝓞 K) (c : ℤ) (e : (𝓞 K)ˣ), ¬2∣c ∧
    aeval alpha (U u b w) = (c : 𝓞 K) * e.val * r^2

#print axioms Pqirred
#print axioms Falpha
end
end JSP546.Sextic
