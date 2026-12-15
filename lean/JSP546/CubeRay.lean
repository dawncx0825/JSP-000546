import JSP546.FourCubeReduction

/-! Four selected offsets force a forbidden progression of cubes. -/
namespace JSP546
open OAI.NumberTheory.Beal.QuarticCube

private lemma cube_res (x : ℕ) : x^3%9=0 ∨ x^3%9=1 ∨ x^3%9=8 := by
  rw [Nat.pow_mod]
  exact (show ∀ j : Fin 9, j.val^3%9=0 ∨ j.val^3%9=1 ∨ j.val^3%9=8 by decide)
    ⟨_,Nat.mod_lt _ (by decide)⟩

theorem no_cube_ray {d E u v w z : ℕ} (hE : 0<E) (hc : E.Coprime d)
    (h : (E+2*d=2*z^3 ∧ E+3*d=3*w^3 ∧ E+4*d=4*v^3 ∧ E+6*d=6*u^3) ∨
         (E=2*z^3+2*d ∧ E=3*w^3+3*d ∧ E=4*v^3+4*d ∧ E=6*u^3+6*d)) :
    False := by
  have hd : ¬2 ∣ d := by
    intro hd
    have hg := Nat.dvd_gcd (by omega : 2 ∣ E) hd
    rw [hc.gcd_eq_one] at hg
    omega
  have ht : ¬3 ∣ d := by
    intro ht
    have hg := Nat.dvd_gcd (by omega : 3 ∣ E) ht
    rw [hc.gcd_eq_one] at hg
    omega
  have h3 : ¬3 ∣ w^3 := by
    have hu := cube_res u
    have hv := cube_res v
    have := cube_res w
    omega
  have hu : (u^3).Coprime d := by
    apply Nat.coprime_of_dvd
    intro p hp hpu hpd
    have hpe : p ∣ E := by
      have h6 := dvd_mul_of_dvd_right hpd 6
      have h7 := dvd_mul_of_dvd_right hpu 6
      rcases h with h|h
      · exact (Nat.dvd_add_iff_left h6).mpr (by rw [h.2.2.2]; exact h7)
      · rw [h.2.2.2]; exact dvd_add h7 h6
    exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hpe hpd)
  have hcop : u.Coprime z := by
    have hu2 : ¬2 ∣ u^3 := by omega
    have hco := ((Nat.prime_two.coprime_iff_not_dvd.mpr hu2).symm.pow_right 1).mul_right hu
    have hdv : (u^3).gcd (z^3) ∣ 2*d := by
      have h1 := Nat.gcd_dvd_left (u^3) (z^3)
      have h2 := Nat.gcd_dvd_right (u^3) (z^3)
      rcases h with h|h
      · rw [show 2*d=3*u^3-z^3 by omega]
        exact Nat.dvd_sub (dvd_mul_of_dvd_right h1 _) h2
      · rw [show 2*d=z^3-3*u^3 by omega]
        exact Nat.dvd_sub h2 (dvd_mul_of_dvd_right h1 _)
    have hco' : (u^3).Coprime (2*d) := by simpa using hco
    exact ((hco'.of_dvd_left (Nat.gcd_dvd_left (u^3) (z^3))).of_dvd_right hdv).gcd_eq_one |>
      fun h' => by
        rw [Nat.gcd_self] at h'
        exact ((show Nat.Coprime (u^3) (z^3) from h').of_dvd_left
          (dvd_pow_self u (by decide : 3≠0))).of_dvd_right (dvd_pow_self z (by decide))
  apply AP.descent (x:=(u:ℤ)) (y:=(z:ℤ)) (z:=(w:ℤ))
  · have hx : u^3 ≠ z^3 := by omega
    exact_mod_cast (show u≠z by intro e; apply hx; rw [e])
  · exact Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop)
  · have hx := cube4 (u:ℤ)
    have hy := cube4 (z:ℤ)
    have he : (u:ℤ)^3+(z:ℤ)^3=2*(w:ℤ)^3 := by exact_mod_cast (show u^3+z^3=2*w^3 by omega)
    have ho : ¬2 ∣ (w:ℤ)^3 := by exact_mod_cast (show ¬2 ∣ w^3 by omega)
    omega
  · have hx := cube3 (u:ℤ)
    have hy := cube3 (z:ℤ)
    have he : (u:ℤ)^3+(z:ℤ)^3=2*(w:ℤ)^3 := by exact_mod_cast (show u^3+z^3=2*w^3 by omega)
    have ho : ¬3 ∣ (w:ℤ)^3 := by exact_mod_cast h3
    omega
  · exact_mod_cast (show u^3+z^3=2*w^3 by omega)

#print axioms no_cube_ray
end JSP546
