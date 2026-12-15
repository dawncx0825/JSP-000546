import JSP546.Grid
import JSP546.SixStep
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Splitting the simultaneous Pythagorean conditions for the short square tests. -/
namespace JSP546.Grid

theorem pair_sq_mod (x : ℕ) :
    x^2 % 8 = 0 ∧ x%2 = 0 ∨ x^2 % 8 = 1 ∧ x%2 = 1 ∨ x^2 % 8 = 4 ∧ x%2 = 0 := by
  have h2 : x%2 = x%8%2 := by omega
  rw [Nat.pow_mod, h2]
  have hlt := Nat.mod_lt x (by decide : 0 < 8)
  interval_cases x % 8 <;> decide

private theorem pair_coprime {q m r k : ℕ} (hc : q.Coprime m)
    (he : q^2 + k*m^2 = r^2) : r.Coprime m := by
  apply (Nat.coprime_pow_left_iff (by decide : 0 < 2) _ _).mp
  rw [← he, sq m, ← mul_assoc, Nat.coprime_add_mul_right_left]
  exact hc.pow_left 2

private theorem split_any {x y m n : ℕ} (hp : 0 < n) (hm : 0 < m)
    (hc : (x+y).Coprime m) (he : x*y=n*m^2) :
    ∃ g A B : ℕ, g ∣ n ∧ x=g*A^2 ∧ y=n/g*B^2 := by
  set d := Nat.gcd x y
  have hxy : 0 < x*y := he.symm ▸ Nat.mul_pos hp (pow_pos hm 2)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left y (Nat.pos_of_mul_pos_right hxy)
  have dx := Nat.gcd_dvd_left x y
  have dy := Nat.gcd_dvd_right x y
  have dc : d.Coprime m := hc.of_dvd_left (dvd_add dx dy)
  have dd : d*d ∣ n :=
    ((dc.mul_left dc).pow_right 2).dvd_of_dvd_mul_right
      (show d*d ∣ n*m^2 by rw [← he]; exact mul_dvd_mul dx dy)
  obtain ⟨k,hk⟩ := dd
  obtain ⟨u,hu⟩ := dx
  obtain ⟨v,hv⟩ := dy
  change x=d*u at hu
  change y=d*v at hv
  have hcop : u.Coprime v := by
    have hd' : x.gcd y=d := rfl
    rw [hu,hv,Nat.gcd_mul_left] at hd'
    exact Nat.mul_left_cancel hd (hd'.trans (Nat.mul_one d).symm)
  have hh : u*v=k*m^2 := by
    rw [hu,hv,hk,mul_mul_mul_comm d u d v,mul_assoc (d*d)] at he
    exact Nat.mul_left_cancel (Nat.mul_pos hd hd) he
  obtain ⟨g,h,U,V,hgh,ha,hb⟩ := Six.split hcop
    (Nat.pos_of_mul_pos_left (hk ▸ hp : 0 < d*d*k)) hh
  have hn : d*g*(d*h)=n := by rw [mul_mul_mul_comm, hgh,hk]
  have hg : 0 < d*g := Nat.pos_of_mul_pos_right (hn.symm ▸ hp : 0 < d*g*(d*h))
  refine ⟨d*g,U,V,⟨d*h,hn.symm⟩,?_,?_⟩
  · rw [hu,ha,mul_assoc]
  · rw [← hn,Nat.mul_div_cancel_left _ hg,hv,hb,mul_assoc]

private theorem sq_product {x y g A B : ℕ} (hx : x=g*A^2) (hy : y=g*B^2) :
    ∃ z : ℕ, x*y=z^2 := by
  exact ⟨g*A*B,by rw [hx,hy]; ring⟩

theorem smaller {A C B q t r s : ℕ} (ha : 0<A) (hc : 0<C) (hb : A+C=B)
    {P G H J : List ℕ} (ok : check A C B P G H J = true) (ht : 0<t) (hp : q.Coprime t) (ht2 : 2 ∣ t)
    (h1 : q^2+A*t^2=r^2) (h2 : q^2+B*t^2=s^2) :
    ∃ m Q R S : ℕ, 0<m ∧ m<t ∧ Q^2+A*m^2=R^2 ∧ Q^2+B*m^2=S^2 := by
  have hr := pair_coprime hp h1
  have hs := pair_coprime hp h2
  have hq2 := Nat.odd_iff.mp (Nat.coprime_two_right.mp (hp.of_dvd_right ht2))
  have hr2 := Nat.odd_iff.mp (Nat.coprime_two_right.mp (hr.of_dvd_right ht2))
  have hs2 := Nat.odd_iff.mp (Nat.coprime_two_right.mp (hs.of_dvd_right ht2))
  have hqr : q ≤ r := by nlinarith
  have hrs : r ≤ s := by nlinarith [Nat.mul_le_mul_right (t^2) (show A ≤ B by omega)]
  obtain ⟨m,hm⟩ := ht2
  let b := (r-q)/2
  let a := q+b
  let c := (s-r)/2
  have hr' : r = a+b := by unfold a b; omega
  have hs' : s = a+b+2*c := by unfold c; omega
  have hd : m ∣ t := ⟨2,by omega⟩
  have hrm := hr.of_dvd_right hd
  have hsm := hs.of_dvd_right hd
  have hab : a*b = A*m^2 := by
    rw [hr', hm] at h1
    unfold a at *
    nlinarith only [h1]
  have hcc : c*(a+b+c) = C*m^2 := by
    rw [hs', hm, ← hb] at h2
    rw [hr', hm] at h1
    nlinarith only [h1,h2]
  have hac : (a+c)*(b+c) = B*m^2 := by rw [← hb]; nlinarith only [hab,hcc]

  have hm0 : 0 < m := by omega
  have co : (a+b).Coprime m := hr' ▸ hrm
  obtain ⟨g,X,Y,hg,hx,hy⟩ := split_any ha hm0 co hab
  obtain ⟨h,Z,D,hh,hz,hd'⟩ := split_any hc hm0 ((show s=c+(a+b+c) by omega) ▸ hsm) hcc
  obtain ⟨j,E,F,hj,he,hf⟩ := split_any (by omega) hm0 ((show s=a+c+(b+c) by omega) ▸ hsm) hac
  have ho : Odd (a+b) := hr' ▸ Nat.odd_iff.mpr hr2
  rcases classes ok ha hc (by omega) hg hh hj hab co ho hx hy hz hd' he hf
      with ⟨hgd,hge⟩|⟨hbd,hbf⟩
  · rw [← hgd] at hd'
    rw [← hge] at he
    obtain ⟨Q,hQ⟩ := sq_product hx he
    obtain ⟨R,hR⟩ := sq_product hx hd'
    obtain ⟨S,hS⟩ := sq_product he hd'
    refine ⟨m,Q,R,S,hm0,by omega,?_,?_⟩
    · rw [← hQ, ← hR, ← hab]
      ring
    · rw [← hQ, ← hS, ← hac]
      ring
  · rw [← hbd] at hd'
    rw [← hbf] at hf
    obtain ⟨Q,hQ⟩ := sq_product hy hf
    obtain ⟨R,hR⟩ := sq_product hy hd'
    obtain ⟨S,hS⟩ := sq_product hf hd'
    refine ⟨m,Q,R,S,hm0,by omega,?_,?_⟩
    · rw [← hQ, ← hR, ← hab]
      ring
    · rw [← hQ, ← hS, ← hac]
      ring

theorem descent {A C B : ℕ} (ha : 0<A) (hc : 0<C) (hb : A+C=B)
    {P G H J : List ℕ} (ok : check A C B P G H J = true)
    (ev : ∀ q t r s : ℕ, q^2+A*t^2=r^2 → q^2+B*t^2=s^2 → 2 ∣ t)
    (q t r s : ℕ) (ht : 0<t) (h1 : q^2+A*t^2=r^2) (h6 : q^2+B*t^2=s^2) : False := by
  induction t using Nat.strong_induction_on generalizing q r s with
  | h t ih =>
    by_cases hprim : q.Coprime t
    · obtain ⟨m,Q,R,S,hm,hmt,h1',h6'⟩ := smaller ha hc hb ok ht hprim (ev _ _ _ _ h1 h6) h1 h6
      exact ih m hmt Q R S hm h1' h6'
    set g := q.gcd t
    have hg : 0 < g := Nat.gcd_pos_of_pos_right _ ht
    have hne : g ≠ 1 := hprim
    obtain ⟨u,hu⟩ := Nat.gcd_dvd_left q t
    obtain ⟨v,hv⟩ := Nat.gcd_dvd_right q t
    change q = g*u at hu
    change t = g*v at hv
    rw [hu,hv,mul_pow,mul_pow,mul_left_comm A,← mul_add] at h1
    rw [hu,hv,mul_pow,mul_pow,mul_left_comm B,← mul_add] at h6
    obtain ⟨w,rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
      (show g^2 ∣ r^2 from ⟨_,h1.symm⟩)
    obtain ⟨z,rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
      (show g^2 ∣ s^2 from ⟨_,h6.symm⟩)
    rw [mul_pow] at h1 h6
    have hv0 : 0 < v := Nat.pos_of_mul_pos_left (hv ▸ ht : 0 < g*v)
    have hv' : v < t := by
      have := Nat.mul_lt_mul_of_pos_right (show 1 < g by omega) hv0
      omega
    exact ih v hv' u w z hv0 (Nat.mul_left_cancel (pow_pos hg 2) h1)
      (Nat.mul_left_cancel (pow_pos hg 2) h6)


#print axioms descent
end JSP546.Grid
