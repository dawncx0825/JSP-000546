import JSP546.EightRows
import JSP546.SixStep
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Splitting the simultaneous Pythagorean conditions with multipliers 105 and 210. -/
namespace JSP546
namespace Eight

private theorem eight_sq_mod (x : ℕ) :
    x^2 % 8 = 0 ∧ x%2 = 0 ∨ x^2 % 8 = 1 ∧ x%2 = 1 ∨ x^2 % 8 = 4 ∧ x%2 = 0 := by
  have h2 : x%2 = x%8%2 := by omega
  rw [Nat.pow_mod, h2]
  have hlt := Nat.mod_lt x (by decide : 0 < 8)
  interval_cases x % 8 <;> decide

private theorem eight_coprime {q m r k : ℕ} (hc : q.Coprime m)
    (he : q^2 + k*m^2 = r^2) : r.Coprime m := by
  apply (Nat.coprime_pow_left_iff (by decide : 0 < 2) _ _).mp
  rw [← he, sq m, ← mul_assoc, Nat.coprime_add_mul_right_left]
  exact hc.pow_left 2

private theorem eight_split {a b m k : ℕ} (hk : Squarefree k)
    (he : a*b = k*m^2) (hc : (a+b).Coprime m) : a.Coprime b := by
  apply Nat.coprime_of_dvd
  intro p hp ha hb
  have hc' := hc.of_dvd_left (dvd_add ha hb)
  have he' : p*p ∣ k*m^2 := he ▸ mul_dvd_mul ha hb
  exact Nat.squarefree_iff_prime_squarefree.mp hk p hp
    (((hc'.mul_left hc').pow_right 2).dvd_of_dvd_mul_right he')

theorem eight_half {q t r s : ℕ} (ht : 0 < t) (hc : q.Coprime t)
    (h1 : q^2+105*t^2=r^2) (h6 : q^2+210*t^2=s^2) :
    ∃ a b c m : ℕ, 0<m ∧ t=2*m ∧ a*b=105*m^2 ∧ c*(a+b+c)=105*m^2 ∧
      (a+c)*(b+c)=210*m^2 ∧ a.Coprime b ∧ c.Coprime (a+b+c) ∧
      (a+c).Coprime (b+c) ∧ Odd (a+b) := by
  have ht2 : 2 ∣ t := by
    have hq := eight_sq_mod q
    have hh := eight_sq_mod t
    have hs := eight_sq_mod s
    omega
  have hr := eight_coprime hc h1
  have hs := eight_coprime hc h6
  have hq2 := Nat.odd_iff.mp (Nat.coprime_two_right.mp (hc.of_dvd_right ht2))
  have hr2 := Nat.odd_iff.mp (Nat.coprime_two_right.mp (hr.of_dvd_right ht2))
  have hs2 := Nat.odd_iff.mp (Nat.coprime_two_right.mp (hs.of_dvd_right ht2))
  have hqr : q ≤ r := by nlinarith
  have hrs : r ≤ s := by nlinarith
  obtain ⟨m,hm⟩ := ht2
  let b := (r-q)/2
  let a := q+b
  let c := (s-r)/2
  have hr' : r = a+b := by unfold a b; omega
  have hs' : s = a+b+2*c := by unfold c; omega
  have hm' : m ∣ t := ⟨2,by omega⟩
  have hrm := hr.of_dvd_right hm'
  have hsm := hs.of_dvd_right hm'
  have hab : a*b = 105*m^2 := by
    rw [hr', hm] at h1
    unfold a at *
    nlinarith only [h1]
  have hcc : c*(a+b+c) = 105*m^2 := by
    rw [hs', hm] at h6
    rw [hr', hm] at h1
    nlinarith only [h1,h6]
  have hac : (a+c)*(b+c) = 210*m^2 := by nlinarith only [hab,hcc]
  have sf105 : Squarefree (105:ℕ) :=
    (Nat.squarefree_mul (by decide : Nat.Coprime 3 35)).mpr
      ⟨Nat.prime_three.squarefree,(Nat.squarefree_mul (by decide : Nat.Coprime 5 7)).mpr
        ⟨(by decide : Nat.Prime 5).squarefree,(by decide : Nat.Prime 7).squarefree⟩⟩
  have sf210 : Squarefree (210:ℕ) :=
    (Nat.squarefree_mul (by decide : Nat.Coprime 2 105)).mpr ⟨Nat.prime_two.squarefree,sf105⟩
  refine ⟨a,b,c,m,by omega,hm,hab,hcc,hac,?_,?_,?_,hr' ▸ Nat.odd_iff.mpr hr2⟩

  · exact eight_split sf105 hab (hr' ▸ hrm)
  · exact eight_split sf105 hcc ((show s = c+(a+b+c) by omega) ▸ hsm)
  · exact eight_split sf210 hac ((show s = a+c+(b+c) by omega) ▸ hsm)

private theorem avoids {a b m p : ℕ} (hp : p.Prime) (hd : p ∣ 105)
    (hab : a*b=105*m^2) (hc : a.Coprime b) : (a+b)%p ≠ 0 := by
  intro h
  have hs := Nat.dvd_of_mod_eq_zero h
  have hh : p ∣ a*b := hab.symm ▸ dvd_mul_of_dvd_left hd _
  apply Nat.not_coprime_of_dvd_of_dvd hp.one_lt _ _ hc
  · rcases hp.dvd_mul.mp hh with ha|hb
    · exact ha
    exact (Nat.dvd_add_iff_left hb).mpr hs
  · rcases hp.dvd_mul.mp hh with ha|hb
    · exact (Nat.dvd_add_iff_right ha).mpr hs
    exact hb

private theorem split105 {x y m n : ℕ} (hp : 0 < n) (hc : x.Coprime y) (he : x*y=n*m^2) :
    ∃ g A B : ℕ, g ∣ n ∧ x=g*A^2 ∧ y=n/g*B^2 := by
  obtain ⟨g,h,A,B,hgh,ha,hb⟩ := Six.split hc hp he
  have hg : 0 < g := Nat.pos_of_mul_pos_right (hgh.symm ▸ hp : 0 < g*h)
  refine ⟨g,A,B,⟨h,hgh.symm⟩,ha,?_⟩
  rw [← hgh, Nat.mul_div_cancel_left h hg]
  exact hb

private theorem sq_product {x y g A B : ℕ} (hx : x=g*A^2) (hy : y=g*B^2) :
    ∃ z : ℕ, x*y=z^2 := by
  exact ⟨g*A*B,by rw [hx,hy]; ring⟩

theorem smaller {q t r s : ℕ} (ht : 0<t) (hc : q.Coprime t)
    (h1 : q^2+105*t^2=r^2) (h2 : q^2+210*t^2=s^2) :
    ∃ m Q R S : ℕ, 0<m ∧ m<t ∧ Q^2+105*m^2=R^2 ∧ Q^2+210*m^2=S^2 := by
  obtain ⟨a,b,c,m,hm,htm,hab,hcd,hef,hx,hy,hz,ho⟩ := eight_half ht hc h1 h2
  obtain ⟨g,A,B,hg,ha,hb⟩ := split105 (by decide : 0<105) hx hab
  obtain ⟨h,C,D,hh,hc',hd⟩ := split105 (by decide : 0<105) hy hcd
  obtain ⟨j,E,F,hj,he,hf⟩ := split105 (by decide : 0<210) hz hef
  have h3 := avoids Nat.prime_three (by decide) hab hx
  have h5 := avoids (by decide : Nat.Prime 5) (by decide) hab hx
  have h2' : (a+b)%2 ≠ 0 := (Nat.odd_iff.mp ho).trans_ne (by decide)
  rcases classes hg hh hj h3 h5 h2' ha hb hc' hd he hf with ⟨hgd,hge⟩|⟨hbd,hbf⟩
  · rw [← hgd] at hd
    rw [← hge] at he
    obtain ⟨Q,hQ⟩ := sq_product ha he
    obtain ⟨R,hR⟩ := sq_product ha hd
    obtain ⟨S,hS⟩ := sq_product he hd
    refine ⟨m,Q,R,S,hm,by omega,?_,?_⟩
    · rw [← hQ, ← hR, ← hab]
      ring
    · rw [← hQ, ← hS, ← hef]
      ring
  · rw [← hbd] at hd
    rw [← hbf] at hf
    obtain ⟨Q,hQ⟩ := sq_product hb hf
    obtain ⟨R,hR⟩ := sq_product hb hd
    obtain ⟨S,hS⟩ := sq_product hf hd
    refine ⟨m,Q,R,S,hm,by omega,?_,?_⟩
    · rw [← hQ, ← hR, ← hab]
      ring
    · rw [← hQ, ← hS, ← hef]
      ring

end Eight

theorem no_105 (q t r s : ℕ) (ht : 0 < t) (h1 : q^2+105*t^2=r^2)
    (h6 : q^2+210*t^2=s^2) : False := by
  induction t using Nat.strong_induction_on generalizing q r s with
  | h t ih =>
    by_cases hc : q.Coprime t
    · obtain ⟨m,Q,R,S,hm,hmt,h1',h6'⟩ := Eight.smaller ht hc h1 h6
      exact ih m hmt Q R S hm h1' h6'
    set g := q.gcd t
    have hg : 0 < g := Nat.gcd_pos_of_pos_right _ ht
    have hne : g ≠ 1 := hc
    obtain ⟨u,hu⟩ := Nat.gcd_dvd_left q t
    obtain ⟨v,hv⟩ := Nat.gcd_dvd_right q t
    change q = g*u at hu
    change t = g*v at hv
    rw [hu,hv,mul_pow,mul_pow,mul_left_comm 105,← mul_add] at h1
    rw [hu,hv,mul_pow,mul_pow,mul_left_comm 210,← mul_add] at h6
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

#print axioms no_105
end JSP546
