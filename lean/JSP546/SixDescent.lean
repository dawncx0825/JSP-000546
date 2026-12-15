import JSP546.SixStep
import JSP546.SixHalf

namespace JSP546
namespace Six

theorem smaller {q t r s : ℕ} (ht : 0<t) (hc : q.Coprime t)
    (h1 : q^2+t^2=r^2) (h6 : q^2+6*t^2=s^2) :
    ∃ m Q R S : ℕ, 0<m ∧ m<t ∧ Q^2+m^2=R^2 ∧ Q^2+6*m^2=S^2 := by
  obtain ⟨a,b,c,m,hm,htm,hab,hcd,hef,hx,hy,hz,ho⟩ := six_half ht hc h1 h6
  obtain ⟨A,B,D,E,ha,hb,hd,he⟩ := choose_side hab hcd hef hx hy hz ho
  rcases he with he|he
  · refine ⟨m,A*E,A*D,D*E,hm,by omega,?_,?_⟩
    · rw [mul_pow,mul_pow,← ha,← hd,← he,← hab]
      ring
    · rw [mul_pow,mul_pow,← ha,← hd,← he,← hef]
      ring
  · refine ⟨m,B*E,B*D,D*E,hm,by omega,?_,?_⟩
    · rw [mul_pow,mul_pow,← hb,← hd,← he,← hab]
      ring
    · rw [mul_pow,mul_pow,← hb,← hd,← he,← hef]
      ring

end Six

theorem no_six (q t r s : ℕ) (ht : 0 < t) (h1 : q^2+t^2=r^2)
    (h6 : q^2+6*t^2=s^2) : False := by
  induction t using Nat.strong_induction_on generalizing q r s with
  | h t ih =>
    by_cases hc : q.Coprime t
    · obtain ⟨m,Q,R,S,hm,hmt,h1',h6'⟩ := Six.smaller ht hc h1 h6
      exact ih m hmt Q R S hm h1' h6'
    set g := q.gcd t
    have hg : 0 < g := Nat.gcd_pos_of_pos_right _ ht
    have hne : g ≠ 1 := hc
    obtain ⟨u,hu⟩ := Nat.gcd_dvd_left q t
    obtain ⟨v,hv⟩ := Nat.gcd_dvd_right q t
    change q = g*u at hu
    change t = g*v at hv
    rw [hu,hv,mul_pow,mul_pow,← mul_add] at h1
    rw [hu,hv,mul_pow,mul_pow,mul_left_comm 6,← mul_add] at h6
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

#print axioms no_six
end JSP546
