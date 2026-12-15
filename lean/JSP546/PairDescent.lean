import JSP546.PairTest
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Splitting the simultaneous Pythagorean conditions for the short square tests. -/
namespace JSP546.PairTest

private theorem pair_sq_mod (x : ℕ) :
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

private theorem pair_split {a b m k : ℕ} (hk : Squarefree k)
    (he : a*b = k*m^2) (hc : (a+b).Coprime m) : a.Coprime b := by
  apply Nat.coprime_of_dvd
  intro p hp ha hb
  have hc' := hc.of_dvd_left (dvd_add ha hb)
  have he' : p*p ∣ k*m^2 := he ▸ mul_dvd_mul ha hb
  exact Nat.squarefree_iff_prime_squarefree.mp hk p hp
    (((hc'.mul_left hc').pow_right 2).dvd_of_dvd_mul_right he')


lemma take {x y m n : ℕ} (hc : x.Coprime y) (hn : 0 < n) (he : x*y=n*m^2) :
    ∃ g : ℕ, g ∣ n ∧ (∃ u : ℕ, x=g*u^2) ∧ (∃ v : ℕ, y=n/g*v^2) := by
  obtain ⟨g,h,u,v,hh,hx,hy⟩ := Six.split hc hn he
  have hg : 0 < g := Nat.pos_of_mul_pos_right (hh.symm ▸ hn : 0 < g*h)
  exact ⟨g,⟨h,hh.symm⟩,⟨u,hx⟩,⟨v,by rw [← hh,Nat.mul_div_cancel_left _ hg,hy]⟩⟩

theorem smaller {A C B q t r s : ℕ} (ha : 0<A) (hc : 0<C) (hb : A+C=B)
    (sa : Squarefree A) (sc : Squarefree C) (sb : Squarefree B)
    (ok : valid A C B) (ht : 0<t) (hp : q.Coprime t) (ht2 : 2 ∣ t)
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
  have cop := pair_split sa hab (hr' ▸ hrm)
  have cop' := pair_split sc hcc ((show s = c+(a+b+c) by omega) ▸ hsm)
  have cop'' := pair_split sb hac ((show s = a+c+(b+c) by omega) ▸ hsm)
  obtain ⟨g,hg,xa,xb⟩ := take cop ha hab
  obtain ⟨h,hh,xc,xd⟩ := take cop' hc hcc
  obtain ⟨j,hj,xe,xf⟩ := take cop'' (by omega) hac
  have ho : Odd (a+b) := hr' ▸ Nat.odd_iff.mpr hr2
  have htst := ok g h j hg hh hj
    (can (Or.inl ⟨rfl,rfl⟩) xa xb xc xd xe xf cop ho)
    (can (Or.inr ⟨rfl,rfl⟩) xa xb xc xd xe xf cop ho)
  obtain ⟨D,hD⟩ := xd
  rcases htst with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩
  · obtain ⟨X,hX⟩ := xa
    obtain ⟨Y,hY⟩ := xe
    rw [h₁,one_mul] at hX
    rw [h₂,one_mul] at hD
    rw [h₃,one_mul] at hY
    refine ⟨m,X*Y,X*D,D*Y,by omega,by omega,?_,?_⟩
    · rw [mul_pow,mul_pow,← hX,← hD,← hY,← hab]; ring
    · rw [mul_pow,mul_pow,← hX,← hD,← hY,← hac]; ring
  · obtain ⟨X,hX⟩ := xb
    obtain ⟨Y,hY⟩ := xf
    rw [h₁,one_mul] at hX
    rw [h₂,one_mul] at hD
    rw [h₃,one_mul] at hY
    refine ⟨m,X*Y,X*D,D*Y,by omega,by omega,?_,?_⟩
    · rw [mul_pow,mul_pow,← hX,← hD,← hY,← hab]; ring
    · rw [mul_pow,mul_pow,← hX,← hD,← hY,← hac]; ring

theorem descent {A C B : ℕ} (ha : 0<A) (hc : 0<C) (hb : A+C=B)
    (sa : Squarefree A) (sc : Squarefree C) (sb : Squarefree B)
    (ok : valid A C B)
    (ev : ∀ q t r s : ℕ, q^2+A*t^2=r^2 → q^2+B*t^2=s^2 → 2 ∣ t)
    (q t r s : ℕ) (ht : 0<t) (h1 : q^2+A*t^2=r^2) (h6 : q^2+B*t^2=s^2) : False := by
  induction t using Nat.strong_induction_on generalizing q r s with
  | h t ih =>
    by_cases hprim : q.Coprime t
    · obtain ⟨m,Q,R,S,hm,hmt,h1',h6'⟩ := smaller ha hc hb sa sc sb ok ht hprim (ev _ _ _ _ h1 h6) h1 h6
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


theorem no_15 (q t r s : ℕ) (ht : 0<t) (h1 : q^2+t^2=r^2)
    (h2 : q^2+15*t^2=s^2) : False := by
  apply descent (by decide : 0<1) (by decide : 0<14) (by decide : 1+14=15)
    squarefree_one
    ((Nat.squarefree_mul (by decide : Nat.Coprime 2 7)).mpr ⟨(by decide : Nat.Prime 2).squarefree,(by decide : Nat.Prime 7).squarefree⟩)
    ((Nat.squarefree_mul (by decide : Nat.Coprime 3 5)).mpr ⟨(by decide : Nat.Prime 3).squarefree,(by decide : Nat.Prime 5).squarefree⟩)
    valid_15 _ q t r s ht (by simpa using h1) h2
  intro x y z w h h'
  have hq := pair_sq_mod x
  have ht' := pair_sq_mod y
  have hr := pair_sq_mod z
  have hs := pair_sq_mod w
  omega

theorem no_10 (q t r s : ℕ) (ht : 0<t) (h1 : q^2+3*t^2=r^2)
    (h2 : q^2+10*t^2=s^2) : False := by
  apply descent (by decide : 0<3) (by decide : 0<7) (by decide : 3+7=10)
    Nat.prime_three.squarefree (by decide : Nat.Prime 7).squarefree
    ((Nat.squarefree_mul (by decide : Nat.Coprime 2 5)).mpr ⟨(by decide : Nat.Prime 2).squarefree,(by decide : Nat.Prime 5).squarefree⟩)
    valid_10 _ q t r s ht h1 h2
  intro x y z w h h'
  have hq := pair_sq_mod x
  have ht' := pair_sq_mod y
  have hs := pair_sq_mod w
  omega

#print axioms no_15
#print axioms no_10
end JSP546.PairTest
