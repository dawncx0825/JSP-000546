import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.LinearCombination

/-!
Let h²F − G² = UH with deg U ≤ 2 and U primitive in a PID.
At a minimal denominator h, the values of U and H at a root of F
cannot share any prime divisor away from the derivative of F.
-/
namespace JSP546.Sextic
open Polynomial

private theorem linear_dvd {L : Type*} [Field L] {V W : L[X]} (hv : V≠0)
    (hd : V.natDegree ≤ 1) (h : V ∣ W^2) : V ∣ W := by
  by_cases h0 : V.natDegree = 0
  · have e := eq_C_of_natDegree_eq_zero h0
    have hne : V.coeff 0 ≠ 0 := by intro he; rw [e,he,map_zero] at hv; contradiction
    rw [e]
    exact ((isUnit_iff_ne_zero.mpr hne).map C).dvd
  have hi := irreducible_of_degree_eq_one (p:=V) (by
    rw [degree_eq_natDegree hv,show V.natDegree=1 by omega]; rfl)
  exact hi.prime.dvd_of_dvd_pow h

private theorem common_root {L : Type*} [Field L] {T G H : L[X]} {a : L}
    (ht : T≠0) (hd : T.natDegree ≤ 2) (eq : -G^2=T*H)
    (u : T.eval a = 0) (v : H.eval a = 0) : T ∣ G := by
  have w : G.eval a = 0 := by
    have he := congrArg (fun P : L[X] => P.eval a) eq
    simpa [u] using he
  obtain ⟨V,hV⟩ := dvd_iff_isRoot.mpr (show T.IsRoot a from u)
  obtain ⟨W,hW⟩ := dvd_iff_isRoot.mpr (show G.IsRoot a from w)
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr (show H.IsRoot a from v)
  rw [hV] at ht hd ⊢
  have hv := right_ne_zero_of_mul ht
  have hx := X_sub_C_ne_zero a
  rw [natDegree_mul hx hv, natDegree_X_sub_C] at hd
  rw [hW]
  refine mul_dvd_mul_left _ (linear_dvd hv (by omega) ⟨-Q,?_⟩)
  rw [hW,hV,hQ] at eq
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  linear_combination -eq

section
variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

private theorem lift_root {p h : R} (hp : Prime p) {T G H B : R[X]}
    (ht : ¬ C p ∣ T) (hd : T.natDegree ≤ 2)
    (eq : C h^2*B-G^2=T*H) (hdh : p∣h)
    {a : R} (hu : p ∣ T.eval a) (hv : p ∣ H.eval a) :
    ∃ S : R[X], C p ∣ G-T*S := by
  let I : Ideal R := Ideal.span {p}
  let : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  let fieldInst := Ideal.Quotient.field I
  let ι := Ideal.Quotient.mk I
  have mk (x : R) : ι x=0 ↔ p ∣ x := by
    rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  have dvd (P : R[X]) : P.map ι = 0 ↔ C p ∣ P := by
    rw [C_dvd_iff_dvd_coeff]
    constructor
    · intro e i
      rw [← mk,← coeff_map,e,coeff_zero]
    · intro e
      ext i
      rw [coeff_zero,coeff_map,mk]
      exact e i
  have he := congrArg (Polynomial.map ι) eq
  rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,
    (mk h).mpr hdh,map_zero,zero_pow (by decide : 2≠0),zero_mul,zero_sub,
    Polynomial.map_pow,Polynomial.map_mul] at he
  have H' : T.map ι ∣ G.map ι := common_root (a:=ι a) ((dvd T).not.mpr ht)
    (natDegree_map_le.trans hd) he (by rw [eval_map_apply,mk]; exact hu)
    (by rw [eval_map_apply,mk]; exact hv)
  obtain ⟨S,hS⟩ := H'
  obtain ⟨s,hs⟩ := Polynomial.map_surjective ι (Ideal.Quotient.mk_surjective (I:=I)) S
  refine ⟨s,(dvd _).mp ?_⟩
  rw [Polynomial.map_sub,Polynomial.map_mul,hS,show s.map ι=S from hs,sub_self]

omit [IsPrincipalIdealRing R] in
private theorem shrink {p h : R} (hp : Prime p) {T G H B S : R[X]}
    (ht : ¬ C p ∣ T) (eq : (C (h*p))^2*B-G^2=T*H)
    (hs : C p ∣ G-T*S) : ∃ G' H' : R[X], C h^2*B-G'^2=T*H' := by
  obtain ⟨g,hg⟩ := hs
  rw [map_mul] at eq
  have hh : (C p)^2*(C h^2*B-g^2) = T*(H+2*G*S-T*S^2) := by
    linear_combination eq + (G-T*S+C p*g)*hg
  have hd := (prime_C_iff.mpr hp).pow_dvd_of_dvd_mul_left 2 ht
    (show (C p)^2 ∣ T*(H+2*G*S-T*S^2) by rw [← hh]; exact dvd_mul_right _ _)
  obtain ⟨k,hk⟩ := hd
  rw [hk,mul_left_comm T] at hh
  exact ⟨g,k,mul_left_cancel₀ (pow_ne_zero _ (prime_C_iff.mpr hp).ne_zero) hh⟩

omit [IsPrincipalIdealRing R] [IsDomain R] in
private theorem derivative_div {p h : R} (hp : Prime p) {T G H B : R[X]}
    (eq : C h^2*B-G^2=T*H)
    {a : R} (ha : B.eval a = 0) (hu : p ∣ T.eval a) (hv : p ∣ H.eval a)
    (hh : ¬ p ∣ h) : p ∣ (derivative B).eval a := by
  have he := congrArg (fun P : R[X] => P.eval a) eq
  simp only [eval_sub,eval_mul,eval_pow,eval_C,ha,mul_zero,zero_sub] at he
  have hg : p ∣ G.eval a := hp.dvd_of_dvd_pow (n:=2) (by
    rw [← neg_neg ((G.eval a)^2),he]
    exact (hu.mul_right _).neg_right)
  have hd := congrArg (fun P : R[X] => P.derivative.eval a) eq
  simp only [map_sub,derivative_mul,derivative_C,derivative_pow,eval_sub,eval_mul,
    eval_add,eval_pow,eval_C,zero_mul,mul_zero,zero_add,Nat.reduceSub,pow_one] at hd
  apply (hp.dvd_or_dvd _).resolve_left (show ¬p ∣ h^2 from fun d => hh (hp.dvd_of_dvd_pow d))
  rw [sub_eq_iff_eq_add.mp hd]
  exact dvd_add (dvd_add (hv.mul_left _) (hu.mul_right _)) ((hg.mul_left _).mul_right _)

theorem denominator_min {B T : R[X]} {a : R}
    (ha : B.eval a = 0) (hd : T.natDegree ≤ 2) (ht : ∀ p, Prime p → ¬ C p ∣ T)
    (hex : ∃ h : R, h ≠ 0 ∧ ∃ G H : R[X], C h^2*B-G^2=T*H) :
    ∃ g t : R, T.eval a * t = g^2 ∧
      ∀ p, Prime p → p ∣ T.eval a → p ∣ t → p ∣ (derivative B).eval a := by
  let S := {h : R | h ≠ 0 ∧ ∃ G H : R[X], C h^2*B-G^2=T*H}
  obtain ⟨h,⟨hh,G,H,eq⟩,hmin⟩ := wellFounded_dvdNotUnit.has_min S hex
  refine ⟨G.eval a, -H.eval a,?_,?_⟩
  · have he := congrArg (fun P : R[X] => P.eval a) eq
    simp only [eval_sub,eval_mul,eval_pow,eval_C,ha,mul_zero,zero_sub] at he
    rw [mul_neg,← he,neg_neg]
  intro p hp hu hv
  rw [dvd_neg] at hv
  apply derivative_div hp eq ha hu hv
  intro ph
  obtain ⟨s,hs⟩ := lift_root hp (ht p hp) hd eq ph hu hv
  obtain ⟨k,hk⟩ := ph
  rw [mul_comm] at hk
  rw [hk] at hh eq
  have hkn := left_ne_zero_of_mul hh
  exact hmin k ⟨hkn,shrink hp (ht p hp) eq hs⟩ ⟨hkn,p,hp.not_isUnit,hk⟩

end
#print axioms denominator_min
end JSP546.Sextic
