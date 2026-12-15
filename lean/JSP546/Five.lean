import JSP546.Four
import Mathlib.Tactic.IntervalCases

/-! Five terms. Control the 2-part of the endpoint not divisible by three
using the two odd inner terms and then apply the four-term theorem. -/
namespace JSP546
namespace Five

theorem split_square {x r y : ℕ} (hx : 0 < x) (he : x*r = y^2) :
    ∃ z, x = x.gcd r * z^2 := by
  set g := x.gcd r
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  have ⟨u,hu⟩ := Nat.gcd_dvd_left x r
  have ⟨v,hv⟩ := Nat.gcd_dvd_right x r
  change x = g*u at hu
  change r = g*v at hv
  have hc : Nat.Coprime u v := by
    have ht : Nat.gcd x r = g := rfl
    rw [hu,hv,Nat.gcd_mul_left] at ht
    exact Nat.mul_left_cancel hg (by rw [ht,mul_one])
  have hy : g ∣ y := by
    apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    rw [← he, sq]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_left x r) (Nat.gcd_dvd_right x r)
  obtain ⟨t,ht⟩ := hy
  rw [hu,hv,ht,mul_pow,mul_mul_mul_comm g u g v,← sq] at he
  have hh := Nat.mul_left_cancel (pow_pos hg 2) he
  obtain ⟨z,hz⟩ := exists_eq_pow_of_mul_eq_pow
    (show IsUnit (gcd u v) by rw [gcd_eq_nat_gcd, hc.gcd_eq_one]; exact isUnit_one) hh
  exact ⟨z,by rw [hu,hz]⟩

def Gap (d x u j : ℕ) := x + j*d = u ∨ u + j*d = x

lemma gap_dvd {d x u j g : ℕ} (hc : Nat.Coprime x d)
    (h : Gap d x u j) (hx : g ∣ x) (hu : g ∣ u) : g ∣ j := by
  apply (hc.of_dvd_left hx).dvd_of_dvd_mul_right
  rcases h with h|h
  · exact (Nat.dvd_add_iff_right hx).mpr (h.symm ▸ hu)
  · exact (Nat.dvd_add_iff_right hu).mpr (h.symm ▸ hx)

lemma kernel {d x u v w t i j k l y : ℕ} (hx : 0 < x) (hc : Nat.Coprime x d)
    (h1 : Gap d x u i) (h2 : Gap d x v j) (h3 : Gap d x w k) (h4 : Gap d x t l)
    (he : x*((u*v)*(w*t)) = y^2) : ∃ g z, g ∣ (i*j)*(k*l) ∧ x = g*z^2 := by
  obtain ⟨z,hz⟩ := split_square hx he
  refine ⟨_,z,?_,hz⟩
  have ⟨a,b,ha,hb,hab⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.gcd_dvd_right x ((u*v)*(w*t)))
  have ⟨a₁,a₂,ha₁,ha₂,ea⟩ := exists_dvd_and_dvd_of_dvd_mul ha
  have ⟨b₁,b₂,hb₁,hb₂,eb⟩ := exists_dvd_and_dvd_of_dvd_mul hb
  have hx' := Nat.gcd_dvd_left x ((u*v)*(w*t))
  rw [hab,ea,eb] at hx' ⊢
  have hA := dvd_trans (dvd_mul_right _ _) hx'
  have hB := dvd_trans (dvd_mul_left _ _) hx'
  exact Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (gap_dvd hc h1 (dvd_trans (dvd_mul_right _ _) hA) ha₁)
      (gap_dvd hc h2 (dvd_trans (dvd_mul_left _ _) hA) ha₂))
    (Nat.mul_dvd_mul (gap_dvd hc h3 (dvd_trans (dvd_mul_right _ _) hB) hb₁)
      (gap_dvd hc h4 (dvd_trans (dvd_mul_left _ _) hB) hb₂))

lemma square_mod (z : ℕ) : z^2%8 = 0 ∨ z^2%8 = 1 ∨ z^2%8 = 4 := by
  have : z%8 < 8 := Nat.mod_lt z (by decide)
  rw [Nat.pow_mod]
  interval_cases (z%8) <;> decide

lemma inner {x : ℕ} (h : ∃ g z : ℕ, g ∣ 6 ∧ x = g*z^2) (ho : ¬2 ∣ x) :
    x%8 = 1 ∨ (x%8 = 3 ∧ 3 ∣ x) := by
  obtain ⟨g,z,hg,rfl⟩ := h
  have hle := Nat.le_of_dvd (by decide : 0 < 6) hg
  have hm := square_mod z
  interval_cases g <;> norm_num at hg <;> omega

lemma last {x : ℕ} (h : ∃ g z : ℕ, g ∣ 24 ∧ x = g*z^2)
    (h3 : ¬3 ∣ x) (ho : ¬2 ∣ x ∨ x%8 = 4) : ∃ z : ℕ, x = z^2 := by
  obtain ⟨g,z,hg,rfl⟩ := h
  have h8 : g ∣ 2^3 := by
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr
      (show ¬3 ∣ g from fun h => h3 (dvd_mul_of_dvd_left h _))).symm.dvd_of_dvd_mul_left
      (show g ∣ 3*2^3 by exact hg)
  obtain ⟨m,hm,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h8
  have hz := square_mod z
  interval_cases m
  · exact ⟨z,by simp⟩
  · norm_num at ho; omega
  · exact ⟨2*z,by ring⟩
  · norm_num at ho; omega
end Five
end JSP546
