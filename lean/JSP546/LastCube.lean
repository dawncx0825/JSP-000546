import JSP546.FourCubeReduction
import JSP546.CubeThree

open Nat
namespace JSP546

private theorem two_gap {a d i j v w : ℕ} (hc : a.Coprime d)
    (he : i+2=j ∨ j+2=i) (ho : ¬2 ∣ a+i*d)
    (hv : a+i*d = v^3) (hw : a+j*d = 3*w^3) : v.Coprime w := by
  let g := Nat.gcd v w
  have dv : g ∣ a+i*d := by
    rw [hv]; exact (Nat.gcd_dvd_left v w).trans (dvd_pow_self _ (by decide))
  have dw : g ∣ a+j*d := by
    rw [hw]; exact dvd_mul_of_dvd_right ((Nat.gcd_dvd_right v w).trans (dvd_pow_self _ (by decide))) _
  have dg : g ∣ 2 := by
    rcases he with h|h
    · simpa only [show j-i=2 by omega] using common_dvd_gap hc dw dv
    · simpa only [show i-j=2 by omega] using common_dvd_gap hc dv dw
  exact ((Nat.dvd_prime Nat.prime_two).mp dg).resolve_right fun h => ho (h ▸ dv)

private theorem impossible_row {x v w : ℕ} (hx : 0 < x) (hc : v.Coprime w)
    (he : 2*(36*x^3)+3*w^3 = 3*v^3) : False := by
  have h : 2*(36*(x:ℤ)^3)+3*(w:ℤ)^3 = 3*(v:ℤ)^3 := by exact_mod_cast he
  refine CubeThree.descent (x:=(v:ℤ)) (y:=-(w:ℤ)) (z:=2*(x:ℤ)) ?_ (by omega) ?_
  · exact (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hc :
      (v:ℤ).natAbs.Coprime (w:ℤ).natAbs)).neg_right
  · rw [(by decide : Odd 3).neg_pow, mul_pow]
    norm_num
    omega

theorem last_cube {a d y : ℕ} (ha : 0 < a) (hd : 0 < d) (hc : a.Coprime d)
    (eq : block a d 3 = y^3) : cube_row a d 6 1 4 9 ∨ cube_row a d 9 4 1 6 := by
  refine (four_cube_reduction ha hd hc eq).resolve_right ?_
  rintro (⟨x,v,z,w,hx,hv,_,hw⟩ | ⟨w,z,v,x,hw,_,hv,hx⟩)
  · have ho : ¬ 2 ∣ a+d := by
      intro h
      have g := Nat.dvd_gcd (by omega : 2 ∣ a) (by omega : 2 ∣ d)
      rw [hc.gcd_eq_one] at g
      omega
    have ht := two_gap (i:=1) (j:=3) (v:=v) hc (by decide) (by omega) (by omega) hw
    exact impossible_row (x:=x) (by by_contra! h; rw [Nat.eq_zero_of_le_zero h] at hx; norm_num at hx; omega)
      ht (by omega)
  · have ho : ¬ 2 ∣ a+2*d := by
      intro h
      have g := Nat.dvd_gcd (by omega : 2 ∣ a) (by omega : 2 ∣ d)
      rw [hc.gcd_eq_one] at g
      omega
    have ht := two_gap (i:=2) (j:=0) (v:=v) (w:=w) hc (by decide) ho (by omega) (by omega)
    exact impossible_row (x:=x) (by by_contra! h; rw [Nat.eq_zero_of_le_zero h] at hx; norm_num at hx; omega)
      ht (by omega)

#print axioms last_cube
end JSP546
