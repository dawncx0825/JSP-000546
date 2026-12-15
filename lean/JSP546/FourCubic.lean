import Mathlib.NumberTheory.FLT.Three
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

namespace JSP546

private theorem takePower {u v y l : ℕ} (h : Nat.Coprime u v) (he : u * v = y ^ l) :
    ∃ r, u = r ^ l := by
  have hu : IsUnit (gcd u v) := by rw [gcd_eq_nat_gcd, h.gcd_eq_one]; exact isUnit_one
  exact exists_eq_pow_of_mul_eq_pow hu he

private theorem power_ne_zero {r u l : ℕ} (hl : 0 < l) (hu : 0 < u)
    (h : u = r ^ l) : r ≠ 0 := by
  rintro rfl
  rw [zero_pow hl.ne'] at h
  omega

private theorem adjacentCoprime {x v z : ℕ} (h : Nat.Coprime x v) (he : x+z=2*v) :
    Nat.Coprime v z := by
  have h1 := Nat.gcd_dvd_left v z
  have h2 := Nat.gcd_dvd_right v z
  have h3 : Nat.gcd v z ∣ x := by
    rw [show x = 2*v-z by omega]
    exact Nat.dvd_sub (h1.mul_left 2) h2
  have h4 := Nat.dvd_gcd h3 h1
  rw [h.gcd_eq_one] at h4
  exact Nat.dvd_one.mp h4

private theorem cube7 {a : ℕ} (h : ∃ r : ℕ, a = r^3) :
    a%7 = 0 ∨ a%7 = 1 ∨ a%7 = 6 := by
  obtain ⟨r,rfl⟩ := h
  have hpow : r^3%7=(r%7)^3%7 := Nat.pow_mod _ _ _
  simp only [hpow]
  have hlt := Nat.mod_lt r (by decide : 0 < 7)
  interval_cases r % 7 <;> decide

private theorem four_ordered_Fermat {x v z w y l : ℕ}
    (hv : 0 < v) (hz : 0 < z) (hw : 0 < w)
    (hvz : x + z = 2*v) (hzw : v + w = 2*z)
    (hcop : Nat.Coprime x v) (hx : x % 4 = 2) (h3 : ¬ 3 ∣ x)
    (hl : 0 < l) (hflt : FermatLastTheoremFor l)
    (he : x*v*z*w = y^l) : False := by
  obtain ⟨q,hq⟩ : 2 ∣ x := by omega
  have hq2 := Nat.coprime_two_right.mpr (show Odd q by rw [Nat.odd_iff]; omega)
  have hv2 := hcop.symm.of_dvd_right (show 2 ∣ x from ⟨q,hq⟩)
  have hw2 := Nat.coprime_two_right.mpr (show Odd w by
    rw [Nat.odd_iff]
    have hh := Nat.odd_iff.mp (Nat.coprime_two_right.mp hv2)
    omega)
  have hv3 : Nat.Coprime x 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
  have hxw : Nat.Coprime x w := by
    rw [← Nat.coprime_mul_right_add_right x w 2, show 2*x+w=3*v by omega]
    exact hv3.mul_right hcop
  have hvzc : Nat.Coprime v z := adjacentCoprime hcop hvz
  have hzwc : Nat.Coprime z w := adjacentCoprime hvzc hzw
  have hvw : Nat.Coprime v w := by
    rw [← Nat.coprime_self_add_right, hzw]
    exact hv2.mul_right hvzc
  have hqv := hcop.of_dvd_left (show q ∣ x from ⟨2,by rw [hq, mul_comm]⟩)
  have hqz : Nat.Coprime q z := by
    rw [← Nat.coprime_mul_right_add_right q z 2, ← hq, hvz]
    exact hq2.mul_right hqv
  obtain ⟨r,hr⟩ := takePower ((hcop.symm.mul_right hvzc).mul_right hvw)
    (show v * (x*z*w) = y^l by rw [← he]; ring)
  obtain ⟨s,hs⟩ := takePower ((hxw.symm.mul_right hvw.symm).mul_right hzwc.symm)
    (show w * (x*v*z) = y^l by rw [← he]; ring)
  have hc : Nat.Coprime (2*z) (q*v*w) :=
    (((hq2.mul_right hqz).symm.mul_right (hv2.mul_right hvzc).symm).mul_right
      (hw2.mul_right hzwc.symm).symm)
  obtain ⟨t,ht⟩ := takePower hc (show 2*z*(q*v*w) = y^l by rw [← he,hq]; ring)
  exact hflt r s t (power_ne_zero hl hv hr) (power_ne_zero hl hw hs)
    (power_ne_zero hl (by positivity) ht) (by rw [← hr, ← hs, ← ht, hzw])

theorem four_endpoint_Fermat (a d y l : ℕ) (ha : 0 < a) (hd : 0 < d)
    (hg : a.gcd d = 1) (hl : 0 < l) (hflt : FermatLastTheoremFor l)
    (h3 : ¬ 3 ∣ a) (h2 : a % 4 = 2 ∨ (a + 3*d) % 4 = 2) :
    ∏ i ∈ Finset.range 4, (a + i*d) ≠ y^l := by
  intro h
  have hc : Nat.Coprime a d := hg
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, zero_mul, add_zero] at h
  rcases h2 with h2|h2
  · exact four_ordered_Fermat (x:=a) (v:=a+d) (z:=a+2*d) (w:=a+3*d)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (Nat.coprime_self_add_right.mpr hc) h2 h3 hl hflt h
  · have hlc : Nat.Coprime (a+3*d) (a+2*d) := by
      rw [show a+3*d=a+2*d+d by omega, Nat.coprime_self_add_left]
      exact ((Nat.coprime_add_mul_right_left a d 2).mpr hc).symm
    exact four_ordered_Fermat (x:=a+3*d) (v:=a+2*d) (z:=a+d) (w:=a) (y:=y)
      (by omega) (by omega) ha (by omega) (by omega)
      hlc h2 (by omega) hl hflt (by rw [← h]; ring)

theorem four_cubic_endpoint (a d y l : ℕ) (ha : 0 < a) (hd : 0 < d)
    (hg : a.gcd d = 1) (hl : 0 < l) (hl3 : 3 ∣ l)
    (h3 : ¬ 3 ∣ a) (h2 : a % 4 = 2 ∨ (a + 3*d) % 4 = 2) :
    ∏ i ∈ Finset.range 4, (a + i*d) ≠ y^l :=
  four_endpoint_Fermat a d y l ha hd hg hl (fermatLastTheoremThree.mono hl3) h3 h2

#print axioms four_endpoint_Fermat
#print axioms four_cubic_endpoint


private theorem four_ordered_cube {x v z w y : ℕ}
    (hv : 0 < v) (hz : 0 < z) (hw : 0 < w)
    (hvz : x + z = 2*v) (hzw : v + w = 2*z)
    (hcop : Nat.Coprime x v) (hx : 2 ∣ x) (h3 : ¬ 3 ∣ x)
    (he : x*v*z*w = y^3) : False := by
  by_cases h : x % 4 = 2
  · exact four_ordered_Fermat hv hz hw hvz hzw hcop h h3 (by decide : 0 < 3)
      fermatLastTheoremThree he
  have hv2 := hcop.symm.of_dvd_right hx
  have hvo := Nat.odd_iff.mp (Nat.coprime_two_right.mp hv2)
  have hw2 := Nat.coprime_two_right.mpr (show Odd w by rw [Nat.odd_iff]; omega)
  have hv3 : Nat.Coprime x 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
  have hxw : Nat.Coprime x w := by
    rw [← Nat.coprime_mul_right_add_right x w 2, show 2*x+w=3*v by omega]
    exact hv3.mul_right hcop
  have hvzc : Nat.Coprime v z := adjacentCoprime hcop hvz
  have hzwc : Nat.Coprime z w := adjacentCoprime hvzc hzw
  have hvw : Nat.Coprime v w := by
    rw [← Nat.coprime_self_add_right, hzw]
    exact hv2.mul_right hvzc
  obtain ⟨q,hq⟩ : 2 ∣ z := by omega
  have hq2 := Nat.coprime_two_right.mpr (show Odd q by rw [Nat.odd_iff]; omega)
  have hqv := hvzc.symm.of_dvd_left (show q ∣ z from ⟨2,by rw [hq, mul_comm]⟩)
  have hqx : Nat.Coprime q x := by
    rw [← Nat.coprime_mul_right_add_right q x 2, ← hq, add_comm, hvz]
    exact hq2.mul_right hqv
  have hqw := hzwc.of_dvd_left (show q ∣ z from ⟨2,by rw [hq, mul_comm]⟩)
  have hc : Nat.Coprime (2*x) (q*v*w) :=
    (((hq2.mul_right hqx).symm.mul_right (hv2.mul_right hcop.symm).symm).mul_right
      (hw2.mul_right hxw.symm).symm)
  have hv7 := cube7 (takePower ((hcop.symm.mul_right hvzc).mul_right hvw)
    (show v * (x*z*w) = y^3 by rw [← he]; ring))
  have hw7 := cube7 (takePower ((hxw.symm.mul_right hvw.symm).mul_right hzwc.symm)
    (show w * (x*v*z) = y^3 by rw [← he]; ring))
  have hx7 := cube7 (takePower hc (show 2*x*(q*v*w) = y^3 by rw [← he,hq]; ring))
  have hq7 := cube7 (takePower ((hq2.mul_right hqx).mul_right (hqv.mul_right hqw))
    (show q * (2*x*(v*w)) = y^3 by rw [← he,hq]; ring))
  have h7 : 7 ∣ Nat.gcd x v := Nat.dvd_gcd (by omega) (by omega)
  rw [hcop.gcd_eq_one] at h7
  omega

theorem four_cubic_odd (a d y l : ℕ) (ha : 0 < a) (hd : 0 < d)
    (hg : a.gcd d = 1) (hl3 : 3 ∣ l) (h3 : ¬ 3 ∣ a) (h2 : Odd d) :
    ∏ i ∈ Finset.range 4, (a + i*d) ≠ y^l := by
  intro h
  obtain ⟨m,rfl⟩ := hl3
  rw [Nat.mul_comm 3 m, pow_mul] at h
  have hc : Nat.Coprime a d := hg
  have hdo := Nat.odd_iff.mp h2
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, zero_mul, add_zero] at h
  by_cases ha2 : 2 ∣ a
  · exact four_ordered_cube (x:=a) (v:=a+d) (z:=a+2*d) (w:=a+3*d)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (Nat.coprime_self_add_right.mpr hc) ha2 h3 h
  · have hlc : Nat.Coprime (a+3*d) (a+2*d) := by
      rw [show a+3*d=a+2*d+d by omega, Nat.coprime_self_add_left]
      exact ((Nat.coprime_add_mul_right_left a d 2).mpr hc).symm
    exact four_ordered_cube (x:=a+3*d) (v:=a+2*d) (z:=a+d) (w:=a) (y:=y^m)
      (by omega) (by omega) ha (by omega) (by omega)
      hlc (by omega) (by omega) (by rw [← h]; ring)

#print axioms four_cubic_odd
end JSP546
