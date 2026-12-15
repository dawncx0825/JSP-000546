import JSP546.CubeUsable
import JSP546.FourCubeReduction
import Mathlib.Tactic.LinearCombination

namespace JSP546.CubeMap

def Point : Prop := ∃ M D Y : ℤ, ¬2 ∣ D ∧ M ≠ 0 ∧ M ≠ D ∧
    Y^2 = (2*M)^6-3*(2*M)^3*D^3+9*D^6

/-- The (1,2,3,4) map from Bennett, Bruin, Győry and Hajdu, §5.2,
with a positive term E immediately before the four selected terms. -/
theorem to_curve {E d u v w z : ℕ} (he : 0<E) (hc : E.Coprime d)
    (hz : 0 < z^3)
    (h : (E+d=u^3 ∧ E+2*d=2*v^3 ∧ E+3*d=3*w^3 ∧ E+4*d=4*z^3) ∨
      (E=u^3+d ∧ E=2*v^3+2*d ∧ E=3*w^3+3*d ∧ E=4*z^3+4*d)) : Point := by
  have hd : ¬2 ∣ d := by
    intro hd
    have := Nat.dvd_gcd (by omega : 2 ∣ E) hd
    rw [hc.gcd_eq_one] at this
    omega
  have hu : ¬2 ∣ u := by intro h'; have := dvd_pow h' (by decide : 3 ≠ 0); omega
  have hw : ¬2 ∣ w := by intro h'; have := dvd_pow h' (by decide : 3 ≠ 0); omega
  have huv : v < u := lt_of_not_ge fun h' => by have := Nat.pow_le_pow_left h' 3; omega
  have hwz : z < w := lt_of_not_ge fun h' => by have := Nat.pow_le_pow_left h' 3; omega
  have hz' : 0 < z := by by_contra! h'; rw [Nat.eq_zero_of_le_zero h'] at hz; contradiction
  have hv : 0 < v := by by_contra! h'; rw [Nat.eq_zero_of_le_zero h'] at h; omega
  have hne : v*z ≠ u*w := (Nat.mul_lt_mul_of_le_of_lt huv.le hwz (by omega)).ne
  have hodd := mt Nat.prime_two.dvd_mul.mp (not_or.mpr ⟨hu,hw⟩)
  refine ⟨(v:ℤ)*z,(u:ℤ)*w,-27*(w:ℤ)^6+36*(w:ℤ)^3*z^3-16*(z:ℤ)^6,
    by exact_mod_cast hodd,by positivity,by exact_mod_cast hne,?_⟩
  have eu : (u:ℤ)^3 = 9*(w:ℤ)^3-8*(z:ℤ)^3 := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (show u^3+8*z^3=9*w^3 by omega)
  have ev : (v:ℤ)^3 = 3*(w:ℤ)^3-2*(z:ℤ)^3 := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (show v^3+2*z^3=3*w^3 by omega)
  rw [show (2*((v:ℤ)*z))^6=((2*((v:ℤ)*z))^3)^2 by ring,
    show ((u:ℤ)*w)^6=(((u:ℤ)*w)^3)^2 by ring]
  simp only [mul_pow,eu,ev]
  ring

#print axioms to_curve
end JSP546.CubeMap
