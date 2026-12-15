import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Degree.Domain
import JSP546.SexticPair
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

namespace JSP546.Sextic
open Polynomial
noncomputable section

private abbrev ι := Int.castRingHom (ZMod 2)

theorem red_zero (a : ℤ) : ι a = 0 ↔ 2 ∣ a := ZMod.intCast_zmod_eq_zero_iff_dvd a 2

theorem red_one (a : ℤ) (h : ¬2 ∣ a) : ι a = 1 := by
  have e : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  exact e _ (mt (red_zero a).mp h)

private theorem mod_derivative (G Q : (ZMod 2)[X]) (t m : ZMod 2)
    (he : G^2-C (t^2)*(X^6-X^3+1) = C m*X*Q^2) :
    C (t^2)*X^2 = C m*Q^2 := by
  have hh := congrArg derivative he
  simp only [map_sub,map_add,derivative_sq,derivative_mul,derivative_C,
    derivative_X_pow,derivative_X,derivative_one] at hh
  have h2 : (2:ZMod 2) = 0 := by decide
  have h3 : ((3:ℕ):ZMod 2) = 1 := by decide
  have h6 : ((6:ℕ):ZMod 2) = 0 := by decide
  simp only [h2,h3,h6,map_zero,map_one,zero_mul,mul_zero,one_mul,mul_one,
    zero_add,add_zero,zero_sub,mul_neg,neg_neg,Nat.reduceSub] at hh
  exact hh

set_option maxHeartbeats 1000000 in
theorem parity {u b w m n T : ℤ} {G Q : ℤ[X]} (hu : 2 ∣ u) (hb : ¬2 ∣ b) (hw : 2 ∣ w)
    (hQ : Q.map ι ≠ 0) (hG : 2 ∣ T → G.map ι ≠ 0) (hm : 2 ∣ n → ¬2 ∣ m)
    (he : C n*(G^2-C (T^2)*F)=C m * U u b w * Q^2) :
    ¬2 ∣ n ∧ ¬2 ∣ T ∧ ¬2 ∣ m ∧ Q.map ι = X := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hf : F.map ι = X^6-X^3+1 := by
    simp only [F,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_mul,
      Polynomial.map_X,Polynomial.map_C,red_one 3 (by decide),red_one 9 (by decide),map_one,one_mul]
  have hv : (U u b w).map ι = X := by
    simp only [U,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
      (red_zero u).mpr hu,(red_zero w).mpr hw,red_one b hb,map_zero,map_one,zero_mul,
      zero_add,add_zero,one_mul]
  have e := congrArg (Polynomial.map ι) he
  simp only [Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_C,Polynomial.map_pow,
    hf,hv] at e
  rw [show ι (T^2)=(ι T)^2 from map_pow ι T 2] at e
  have hn : ¬2 ∣ n := by
    intro h
    rw [(red_zero n).mpr h,red_one m (hm h),map_zero,map_one,zero_mul,one_mul] at e
    exact (mul_ne_zero X_ne_zero (pow_ne_zero _ hQ)) e.symm
  rw [red_one n hn,map_one,one_mul] at e
  have der := mod_derivative (G.map ι) (Q.map ι) (ι T) (ι m) e
  have ht : ¬2 ∣ T := by
    intro h
    have hz := (red_zero T).mpr h
    rw [hz,zero_pow (by decide : 2 ≠ 0),map_zero,zero_mul] at der
    have z := (mul_eq_zero.mp der.symm).resolve_right (pow_ne_zero _ hQ)
    rw [hz,zero_pow (by decide : 2 ≠ 0),map_zero,zero_mul,sub_zero,z,zero_mul,zero_mul] at e
    exact (pow_ne_zero _ (hG h)) e
  rw [red_one T ht,one_pow,map_one,one_mul] at der
  have hm' : ¬2 ∣ m := by
    intro h
    rw [(red_zero m).mpr h,map_zero,zero_mul] at der
    exact (pow_ne_zero _ X_ne_zero) der
  rw [red_one m hm',map_one,one_mul] at der
  refine ⟨hn,ht,hm',?_⟩
  have h2 : (2:(ZMod 2)[X])=0 := by
    simpa only [map_ofNat,map_zero] using congrArg (C : ZMod 2 →+* (ZMod 2)[X]) (show (2:ZMod 2) = 0 by decide)
  apply sub_eq_zero.mp
  apply eq_zero_of_pow_eq_zero (n:=2)
  rw [sub_sq,h2,zero_mul,zero_mul,sub_zero,der,← two_mul,h2,zero_mul]

#print axioms parity
end
end JSP546.Sextic
