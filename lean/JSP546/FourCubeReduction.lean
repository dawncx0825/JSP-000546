import JSP546.FourCubeCases
import OAI.NumberTheory.Beal.QuarticCube.Progression

namespace JSP546
open Nat Finset OAI.NumberTheory.Beal.QuarticCube

private theorem cube_even {x : ℕ} (h : 2 ∣ x^3) : 8 ∣ x^3 :=
  pow_dvd_pow_of_dvd (Nat.prime_two.dvd_of_dvd_pow h) 3

private theorem cube_triple {a d x y z : ℕ} (hd : 0 < d) (hc : a.Coprime d)
    (ho : ¬ 2 ∣ a) (he : 2 ∣ d) (h3 : ¬ 3 ∣ a+d)
    (hx : a = x^3) (hy : a+d = y^3) (hz : a+2*d = z^3) : False := by
  have hco : a.Coprime (a+2*d) :=
    Nat.coprime_self_add_right.mpr (((Nat.prime_two.coprime_iff_not_dvd.mpr ho).symm).mul_right hc)
  rw [hz,hx,Nat.coprime_pow_left_iff (by decide),Nat.coprime_pow_right_iff (by decide)] at hco
  have hxa : (a:ℤ) = (x:ℤ)^3 := by exact_mod_cast hx
  have hya : (a:ℤ)+d = (y:ℤ)^3 := by exact_mod_cast hy
  have hza : (a:ℤ)+2*d = (z:ℤ)^3 := by exact_mod_cast hz
  apply AP.descent (x:=(x:ℤ)) (y:=(z:ℤ)) (z:=(y:ℤ))
  · intro hh
    rw [hh] at hxa
    omega
  · exact Int.isCoprime_iff_nat_coprime.mpr (by simpa using hco)
  · have hx4 := cube4 (x:ℤ)
    have hz4 := cube4 (z:ℤ)
    omega
  · have hx3 := cube3 (x:ℤ)
    have hz3 := cube3 (z:ℤ)
    omega
  · omega

theorem four_pure_cubes {a d : ℕ} (hd : 0 < d) (hc : a.Coprime d) :
    ¬ cube_row a d 1 1 1 1 := by
  rintro ⟨x,y,z,w,hx,hy,hz,hw⟩
  simp only [one_mul] at hx hy hz hw
  have ho : ¬2 ∣ a := by
    intro h
    have h1 := cube_even (show 2 ∣ x^3 by omega)
    have h2 := cube_even (show 2 ∣ z^3 by omega)
    have h3 := Nat.dvd_gcd h (show 2 ∣ d by omega)
    rw [hc.gcd_eq_one] at h3
    omega
  have he : 2 ∣ d := by
    by_contra h
    have h1 := cube_even (show 2 ∣ y^3 by omega)
    have h2 := cube_even (show 2 ∣ w^3 by omega)
    omega
  by_cases h3 : 3 ∣ a+d
  · have hn : ¬ 3 ∣ a+2*d := by
      intro h
      have h1 := Nat.dvd_gcd (show 3 ∣ a by omega) (show 3 ∣ d by omega)
      rw [hc.gcd_eq_one] at h1
      omega
    exact cube_triple hd (Nat.coprime_add_self_left.mpr hc) (by omega) he (by omega)
      hy (by omega : a+d+d=z^3) (by omega : a+d+2*d=w^3)
  · exact cube_triple hd hc ho he h3 hx hy hz

theorem four_cube_reduction {a d y : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hc : a.Coprime d) (eq : block a d 3 = y^3) :
    (cube_row a d 6 1 4 9 ∨ cube_row a d 9 4 1 6) ∨
    (cube_row a d 36 1 2 3 ∨ cube_row a d 3 2 1 36) := by
  have h := (four_cube_cases ha hd hc eq).resolve_left (four_pure_cubes hd hc)
  exact or_assoc.mpr h

#print axioms four_pure_cubes
#print axioms four_cube_reduction
end JSP546
