import JSP546.LastCube
import Mathlib.Tactic.LinearCombination

/-!
An elementary reduction of the remaining four-term cube pattern to the genus-two
curve in Bennett, Bruin, Győry and Hajdu, Proc. London Math. Soc. 92 (2006),
§5.2, doi:10.1112/S0024611505015625. The denominator cancels one cube and
the remaining model has integral coordinates.
-/
namespace JSP546

private theorem no_equal_ratios {u v w z : ℕ}
    (hu : 0 < u) (hz : 0 < z)
    (h1 : u^3+3*z^3=2*w^3) (h2 : v^3+9*z^3=8*w^3) :
    2*u*w ≠ 2*(v*z) := by
  intro eq
  rw [mul_assoc] at eq
  have h3 := congrArg (fun m : ℕ => m^3) (show u*w=v*z by omega)
  rw [mul_pow,mul_pow] at h3
  have h4 : 2*w^3=9*z^3 := by
    have e : (2*(w:ℤ)^3-9*(z:ℤ)^3)*((w:ℤ)^3-(z:ℤ)^3) = 0 := by
      have e1 : (u:ℤ)^3+3*(z:ℤ)^3=2*(w:ℤ)^3 := by exact_mod_cast h1
      have e2 : (v:ℤ)^3+9*(z:ℤ)^3=8*(w:ℤ)^3 := by exact_mod_cast h2
      have e3 : (u:ℤ)^3*(w:ℤ)^3=(v:ℤ)^3*(z:ℤ)^3 := by exact_mod_cast h3
      linear_combination e3 - (w:ℤ)^3*e1 + (z:ℤ)^3*e2
    rcases mul_eq_zero.mp e with h|h
    · exact_mod_cast sub_eq_zero.mp h
    · have h5 : w^3=z^3 := by exact_mod_cast sub_eq_zero.mp h
      have := (show 0 < u^3 by positivity)
      omega
  have hw : 0 < w := by
    have h := (show 0 < z^3 by positivity)
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh] at h4
    norm_num at h4
    omega
  have h5 := congrArg (fun n : ℕ => n.factorization 2) h4
  change (2*w^3).factorization 2=(9*z^3).factorization 2 at h5
  rw [Nat.factorization_mul (by decide) (pow_ne_zero _ hw.ne'),
    Nat.factorization_mul (by decide) (pow_ne_zero _ hz.ne'),
    Nat.factorization_pow,Nat.factorization_pow,Finsupp.add_apply,Finsupp.add_apply,
    Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,
    Nat.prime_two.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 9)] at h5
  omega

theorem genus_two_odd_of_cube {a d y : ℕ} (ha : 0 < a) (hd : 0 < d) (hc : a.Coprime d)
    (eq : block a d 3 = y^3) :
    ∃ X D : ℕ, ∃ Y : ℤ, 0<X ∧ 0<D ∧ X≠2*D ∧ 2 ∣ X ∧ ¬2 ∣ D ∧
      Y^2 = (X:ℤ)^6-3*(X:ℤ)^3*(D:ℤ)^3+9*(D:ℤ)^6 := by
  obtain ⟨u,v,w,z,hu,hv,hw,hz,ho,h1,h2⟩ :
      ∃ u v w z : ℕ, 0<u ∧ 0<v ∧ 0<w ∧ 0<z ∧ ¬2 ∣ v*z ∧ u^3+3*z^3=2*w^3 ∧ v^3+9*z^3=8*w^3 := by
    have aux {r : ℕ} (h : 0<r^3) : 0<r := by
      by_contra! hh
      rw [Nat.eq_zero_of_le_zero hh] at h
      contradiction
    have odd' {v z : ℕ} (ho : ¬2 ∣ v^3) (ho' : ¬2 ∣ z^3) : ¬2∣v*z := by
      intro h
      rcases Nat.prime_two.dvd_mul.mp h with h|h
      · exact ho (h.trans (dvd_pow_self _ (by decide)))
      · exact ho' (h.trans (dvd_pow_self _ (by decide)))
    have hc' : ¬ (2 ∣ a ∧ 2 ∣ d) := by
      rintro ⟨ha',hd'⟩
      have h := Nat.dvd_gcd ha' hd'
      rw [hc.gcd_eq_one] at h
      omega
    rcases last_cube ha hd hc eq with ⟨u,v,w,z,h1,h2,h3,h4⟩|⟨z,w,v,u,h1,h2,h3,h4⟩ <;>
      exact ⟨u,v,w,z,aux (by omega),aux (by omega),aux (by omega),aux (by omega),odd' (by omega) (by omega),by omega,by omega⟩
  refine ⟨2*u*w,v*z,16*(w:ℤ)^6-36*(w:ℤ)^3*z^3+27*(z:ℤ)^6,
    by positivity,by positivity,no_equal_ratios hu hz h1 h2,by rw [mul_assoc]; exact dvd_mul_right _ _,ho,?_⟩
  have eu : (u:ℤ)^3 = 2*(w:ℤ)^3-3*(z:ℤ)^3 := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast h1
  have ev : (v:ℤ)^3 = 8*(w:ℤ)^3-9*(z:ℤ)^3 := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast h2
  push_cast
  rw [show (2*(u:ℤ)*w)^6=((2*(u:ℤ)*w)^3)^2 by ring,
    show ((v:ℤ)*z)^6=(((v:ℤ)*z)^3)^2 by ring]
  simp only [mul_pow,eu,ev]
  ring

theorem genus_two_of_cube {a d y : ℕ} (ha : 0 < a) (hd : 0 < d) (hc : a.Coprime d)
    (eq : block a d 3 = y^3) :
    ∃ X D : ℕ, ∃ Y : ℤ, 0<X ∧ 0<D ∧ X≠2*D ∧
      Y^2 = (X:ℤ)^6-3*(X:ℤ)^3*(D:ℤ)^3+9*(D:ℤ)^6 := by
  obtain ⟨X,D,Y,hX,hD,hne,_,_,he⟩ := genus_two_odd_of_cube ha hd hc eq
  exact ⟨X,D,Y,hX,hD,hne,he⟩

#print axioms genus_two_odd_of_cube
#print axioms genus_two_of_cube
end JSP546
