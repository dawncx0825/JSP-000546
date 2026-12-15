import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Splitting the simultaneous Pythagorean conditions with multipliers one and six. -/
namespace JSP546

private theorem six_sq_mod (x : ℕ) :
    x^2 % 8 = 0 ∧ x%2 = 0 ∨ x^2 % 8 = 1 ∧ x%2 = 1 ∨ x^2 % 8 = 4 ∧ x%2 = 0 := by
  have h2 : x%2 = x%8%2 := by omega
  rw [Nat.pow_mod, h2]
  have hlt := Nat.mod_lt x (by decide : 0 < 8)
  interval_cases x % 8 <;> decide

private theorem six_coprime {q m r k : ℕ} (hc : q.Coprime m)
    (he : q^2 + k*m^2 = r^2) : r.Coprime m := by
  apply (Nat.coprime_pow_left_iff (by decide : 0 < 2) _ _).mp
  rw [← he, sq m, ← mul_assoc, Nat.coprime_add_mul_right_left]
  exact hc.pow_left 2

private theorem six_split {a b m k : ℕ} (hk : Squarefree k)
    (he : a*b = k*m^2) (hc : (a+b).Coprime m) : a.Coprime b := by
  apply Nat.coprime_of_dvd
  intro p hp ha hb
  have hc' := hc.of_dvd_left (dvd_add ha hb)
  have he' : p*p ∣ k*m^2 := he ▸ mul_dvd_mul ha hb
  exact Nat.squarefree_iff_prime_squarefree.mp hk p hp
    (((hc'.mul_left hc').pow_right 2).dvd_of_dvd_mul_right he')

theorem six_half {q t r s : ℕ} (ht : 0 < t) (hc : q.Coprime t)
    (h1 : q^2+t^2=r^2) (h6 : q^2+6*t^2=s^2) :
    ∃ a b c m : ℕ, 0<m ∧ t=2*m ∧ a*b=m^2 ∧ c*(a+b+c)=5*m^2 ∧
      (a+c)*(b+c)=6*m^2 ∧ a.Coprime b ∧ c.Coprime (a+b+c) ∧
      (a+c).Coprime (b+c) ∧ Odd (a+b) := by
  have ht2 : 2 ∣ t := by
    have hq := six_sq_mod q
    have hh := six_sq_mod t
    have hs := six_sq_mod s
    omega
  have hr := six_coprime (k:=1) hc (by simpa only [one_mul] using h1)
  have hs := six_coprime hc h6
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
  have hab : a*b = m^2 := by
    rw [hr', hm] at h1
    unfold a at *
    nlinarith only [h1]
  have hcc : c*(a+b+c) = 5*m^2 := by
    rw [hs', hm] at h6
    rw [hr', hm] at h1
    nlinarith only [h1,h6]
  have hac : (a+c)*(b+c) = 6*m^2 := by nlinarith only [hab,hcc]
  refine ⟨a,b,c,m,by omega,hm,hab,hcc,hac,?_,?_,?_,hr' ▸ Nat.odd_iff.mpr hr2⟩
  · exact six_split (squarefree_one : Squarefree (1:ℕ)) (by simpa only [one_mul] using hab)
      (hr' ▸ hrm)
  · exact six_split ((by decide : Nat.Prime 5).squarefree) hcc
      ((show s = c+(a+b+c) by omega) ▸ hsm)
  · exact six_split ((Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr
      ⟨Nat.prime_two.squarefree,Nat.prime_three.squarefree⟩) hac
      ((show s = a+c+(b+c) by omega) ▸ hsm)

#print axioms six_half
end JSP546
