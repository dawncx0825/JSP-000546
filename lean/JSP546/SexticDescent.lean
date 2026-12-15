import JSP546.SexticDefs
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas

/-! A coefficientwise infinite descent using powers of two. -/
namespace JSP546.Sextic
open Polynomial

private theorem cm (p q : ℤ[X]) (n : ℕ) :
    (p*q).coeff n = ∑ i ∈ Finset.range (n+1), p.coeff i * q.coeff (n-i) := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j) n

private structure System (u b w p q r a d e f m t : ℤ) : Prop where
  ha : ¬2∣a
  hf : ¬2∣f
  h1 : 2*e*f = m*(b*r^2+2*w*q*r)
  h5 : 2*d*a = m*(b*p^2+2*u*q*p)
  h2 : e^2+2*d*f = m*(u*r^2+2*b*q*r+w*(q^2+2*p*r))
  h4 : d^2+2*e*a = m*(w*p^2+2*b*q*p+u*(q^2+2*p*r))

private theorem co {x : ℤ} (h : ¬ 2 ∣ x) : IsCoprime 2 x :=
  ⟨-(x/2),1,by omega⟩

private theorem odd_sq {x y u m p : ℤ} (hy : ¬2 ∣ y) (hu : 2 ∣ u)
    (h : x^2-y^2=m*u*p^2) : ¬2 ∣ x := by
  intro hx
  apply hy
  apply Int.prime_two.dvd_of_dvd_pow (n:=2)
  rw [show y^2=x^2-m*u*p^2 by linear_combination -h]
  exact dvd_sub (hx.trans (dvd_pow_self _ (by decide))) (((hu.mul_left m).mul_right _))

set_option maxHeartbeats 1000000 in
private theorem unpack {u b w p q r a d e f m t : ℤ} (hu : 2∣u) (hw : 2∣w) (ht : ¬2∣t)
    (h : (cubic a d e f)^2 - C (t^2)*F = C m * U u b w * (U p q r)^2) :
    System u b w p q r a d e f m t := by
  have h0 := congrArg (fun P : ℤ[X] => P.coeff 0) h
  have h1 := congrArg (fun P : ℤ[X] => P.coeff 1) h
  have h2 := congrArg (fun P : ℤ[X] => P.coeff 2) h
  have h4 := congrArg (fun P : ℤ[X] => P.coeff 4) h
  have h5 := congrArg (fun P : ℤ[X] => P.coeff 5) h
  have h6 := congrArg (fun P : ℤ[X] => P.coeff 6) h
  simp only [sq, coeff_sub, cm, Finset.sum_range_succ, Finset.sum_range_zero, coeff_C,
    Nat.reduceSub] at h0 h1 h2 h4 h5 h6
  norm_num only [cubic,F,U,coeff_sub,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,
    coeff_X_pow,ite_true,ite_false,zero_add,add_zero,zero_mul,mul_zero,mul_one,one_mul,
    Finset.sum_range_zero,sub_zero] at h0 h1 h2 h4 h5 h6
  constructor
  · apply odd_sq (m:=m) (p:=p) ht hu
    linear_combination h6
  · apply odd_sq (m:=m) (p:=r) (show ¬2∣3*t by omega) hw
    linear_combination h0
  · linear_combination h1
  · linear_combination h5
  · linear_combination h2
  · linear_combination h4

private theorem cut {n : ℕ} {x : ℤ} (h : 2^(n+1) ∣ 2*x) : 2^n ∣ x := by
  rw [pow_succ'] at h
  exact (mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)).mp h

private theorem small {n m : ℕ} {x : ℤ} (le : m≤n) (h : 2^n ∣ x) : 2^m ∣ x :=
  (pow_dvd_pow 2 le).trans h

private theorem twice {n : ℕ} {x y : ℤ} (hx : 2^n ∣ x) (hy : 2^n ∣ y) :
    2^(2*n) ∣ x*y := by
  rw [two_mul,pow_add]
  exact mul_dvd_mul hx hy

private theorem narrow {n : ℕ} {m a b d u q p : ℤ} (ha : ¬2∣a)
    (hu : 2^n ∣ u) (hp : 2^n ∣ p)
    (eq : 2*d*a = m*(b*p^2+2*u*q*p)) : 2^(2*n) ∣ 2*d := by
  apply (co ha).pow_left.dvd_of_dvd_mul_right
  rw [eq]
  apply dvd_mul_of_dvd_right
  rw [sq,mul_assoc (2*u)]
  exact dvd_add ((twice hp hp).mul_left b) (twice (hu.mul_left 2) (hp.mul_left q))

private theorem to_sq {n : ℕ} (hn : 2≤n) {x : ℤ} (h : 2^(2*n) ∣ 2*x) :
    2^(n+2) ∣ x^2 := by
  have hx : 2^n ∣ x := cut (small (by omega) h)
  rw [sq]
  exact small (by omega) (twice hx hx)

private theorem left {x y z : ℤ} (hz : x ∣ z) (h : x ∣ y+z) : x ∣ y :=
  by simpa using dvd_sub h hz

private theorem right {x y z : ℤ} (hy : x ∣ y) (h : x ∣ y+z) : x ∣ z :=
  left hy (by rw [add_comm]; exact h)

private theorem base {u b w p q r a d e f m t : ℤ}
    (hb : ¬2∣b) (hm : ¬2∣m) (hu : 2^3 ∣ u) (hw : 2^2 ∣ w) (hp : 2^2 ∣ p)
    (s : System u b w p q r a d e f m t) : 2^2 ∣ r := by
  have h := narrow s.ha (small (by decide : 2 ≤ 3) hu) hp s.h5
  have he : 2^3 ∣ 2*e := by
    apply (co s.ha).pow_left.dvd_of_dvd_mul_right
    rw [show 2*e*a = m*(w*p^2+2*b*q*p+u*(q^2+2*p*r))-d^2 by linear_combination s.h4]
    refine dvd_sub (dvd_mul_of_dvd_right (dvd_add (dvd_add ?_ ?_) (hu.mul_right _)) _) ?_
    · rw [sq]; exact (small (by decide : 3≤2*2) (twice hp hp)).mul_left _
    · rw [mul_assoc 2 b q, mul_assoc 2, pow_succ']
      exact mul_dvd_mul_left _ (hp.mul_left _)
    · exact small (by decide : 3≤2+2) (to_sq (by decide) h)
  have hr : 2^3 ∣ r^2 := by
    apply (co hb).pow_left.dvd_of_dvd_mul_left
    refine left (show (2:ℤ)^3 ∣ 2*w*q*r from ?_) ?_
    · rw [pow_succ']; exact ((mul_dvd_mul_left 2 hw).mul_right _).mul_right _
    · apply (co hm).pow_left.dvd_of_dvd_mul_left
      rw [← s.h1]
      exact he.mul_right _
  have h2 : (2:ℤ)^2 ∣ r^2 := small (by decide : 2≤3) hr
  have h1 := Int.prime_two.dvd_of_dvd_pow ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans h2)
  obtain ⟨R,hR⟩ := h1
  rw [hR,mul_pow] at hr
  have hR' : 2 ∣ R^2 := (mul_dvd_mul_iff_left (by decide : (2:ℤ)^2 ≠ 0)).mp hr
  rw [hR,pow_succ']
  exact mul_dvd_mul_left 2 (by simpa using Int.prime_two.dvd_of_dvd_pow hR')

private theorem improve {n : ℕ} (hn : 2≤n)
    {x y z b p q r u w m : ℤ} (hm : ¬2∣m) (hb : ¬2∣b) (hq : ¬2∣q)
    (hp : 2^n ∣ p) (hr : 2^n ∣ r)
    (hx : 2^(2*n) ∣ 2*x) (hy : 2^(2*n) ∣ 2*y)
    (eq : x^2+2*y*z = m*(u*r^2+2*b*q*r+w*(q^2+2*p*r))) :
    2^(n+1) ∣ w ∧ (2^(n+2) ∣ w → 2^(n+1) ∣ r) := by
  have hl : 2^(n+2) ∣ 2*b*q*r+w*q^2 := by
    have H : 2^(n+2) ∣ x^2+2*y*z :=
      dvd_add (to_sq hn hx) ((small (by omega) hy).mul_right z)
    rw [eq] at H
    have H' := (co hm).pow_left.dvd_of_dvd_mul_left H
    have T : 2^(n+2) ∣ u*r^2+w*(2*p*r) := by
      rw [sq]
      exact dvd_add ((small (by omega) (twice hr hr)).mul_left _)
        ((small (by omega) (twice (hp.mul_left 2) hr)).mul_left _)
    convert dvd_sub H' T using 1
    ring
  have hp' : 2^(n+1) ∣ 2*b*q*r := by
    rw [show 2*b*q*r=2*(b*q*r) by ring,pow_succ']
    exact mul_dvd_mul_left _ (hr.mul_left _)
  constructor
  · apply (co hq).pow.dvd_of_dvd_mul_right
    exact right hp' (small (by omega) hl)
  · intro hw
    have H : 2^(n+2) ∣ 2*b*q*r := left (hw.mul_right _) hl
    rw [show 2*b*q*r=2*(b*q*r) by ring] at H
    exact ((co hb).mul_right (co hq)).pow_left.dvd_of_dvd_mul_left (cut H)

private def P (n : ℕ) : Prop :=
  ∀ u b w p q r a d e f m t, Admissible u b w → Admissible p q r →
    ¬2∣m → System u b w p q r a d e f m t →
    2^(n+1) ∣ u → 4 ∣ w → 2^n ∣ p ∧ 2^n ∣ r ∧ 2^(n+1) ∣ w

private theorem power (lower : Lower) (half : Half) (n : ℕ) (hn : 2≤n) : P n := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro u b w p q r a d e f m t hU hB hm s hu hw
    have hp := lower _ _ _ hB
    have hr := base hU.2.1 hm hu hw hp s
    have hd := narrow s.ha (small (by decide : 2≤3) hu) hp s.h5
    have he := narrow (n:=2) s.hf hw hr s.h1
    exact ⟨hp, hr, (improve (by decide) hm hU.2.1 hB.2.1 hp hr he hd s.h2).1⟩
  | succ n hn ih =>
    intro u b w p q r a d e f m t hU hB hm s hu hw
    obtain ⟨hp,hr,hw'⟩ := ih u b w p q r a d e f m t hU hB hm s (small (by omega) hu) hw
    have hd := narrow s.ha (small (by omega) hu) hp s.h5
    have he := narrow s.hf (small (by omega) hw') hr s.h1
    have hp' := (improve hn hm hU.2.1 hB.2.1 hr hp hd he
      (by rw [mul_right_comm 2 r p]; exact s.h4 : d^2+2*e*a=m*(w*p^2+2*b*q*p+u*(q^2+2*r*p)))).2 hu
    have hr0 : 4 ∣ r := small (m:=2) hn hr
    obtain ⟨P,Q,R,A,D,E,L,M,T,hC,hM,hT,h⟩ := half p q r hB hr0
    have hr' := (ih p q r P Q R A D E L M T hB hC hM (unpack hB.1 hB.2.2.1 hT h)
      hp' hr0).2.2
    have hd' := narrow s.ha (small (by omega) hu) hp' s.h5
    have he' := narrow s.hf hw' hr' s.h1
    exact ⟨hp',hr',(improve (by omega) hm hU.2.1 hB.2.1 hp' hr' he' hd' s.h2).1⟩

theorem descent (lower : Lower) (half : Half) {u b w : ℤ} (hU : Admissible u b w)
    (hw : 4 ∣ w) {n : ℕ} (hn : 2 ≤ n) (hu : 2^(n+1) ∣ u) : 2^(n+1) ∣ w := by
  obtain ⟨p,q,r,a,d,e,f,m,t,hB,hm,ht,h⟩ := half u b w hU hw
  exact (power lower half n hn u b w p q r a d e f m t hU hB hm
    (unpack hU.1 hU.2.2.1 ht h) hu hw).2.2

#print axioms descent
end JSP546.Sextic
