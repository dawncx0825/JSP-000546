import JSP546.Mass
import Mathlib.Tactic.NormNum.Prime

namespace JSP546
open Nat Finset

theorem isolated_factor {a d n i l y p : ℕ}
    (ha : 0 < a) (hc : a.Coprime d) (eq : block a d n = y^l)
    (hi : i ≤ n) (hp : p.Prime) (h₁ : i < p) (h₂ : n < i+p)
    (hdv : p ∣ a+i*d) : l ≤ (a+i*d).factorization p := by
  have hm := mem_range.mpr (show i < n+1 by omega)
  have h : (block a d n).factorization p = (a+i*d).factorization p := by
    unfold block
    rw [Nat.factorization_prod_apply (fun j _ => (show a+j*d ≠ 0 by omega))]
    apply sum_eq_single_of_mem i hm
    intro j hj hji
    have hj' := mem_range.mp hj
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    rcases lt_or_gt_of_ne hji with hlt|hlt
    · have := Nat.le_of_dvd (show 0 < i-j by omega) (common_dvd_gap hc hdv h)
      omega
    · have := Nat.le_of_dvd (show 0 < j-i by omega) (common_dvd_gap hc h hdv)
      omega
  have hpos := hp.factorization_pos_of_dvd (show a+i*d ≠ 0 by omega) hdv
  rw [← h, eq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hpos ⊢
  exact Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left hpos)

theorem four_inner_full {a d i l y : ℕ}
    (ha : 0 < a) (hc : a.Coprime d) (eq : block a d 3 = y^l)
    (hi : i = 1 ∨ i = 2) (ho : ¬2 ∣ a+i*d) :
    ∀ p : ℕ, p.Prime → ¬ p ∣ 1 → p ∣ a+i*d → l ≤ (a+i*d).factorization p := by
  intro p hp _ hdv
  have hne : p ≠ 2 := by intro h; apply ho; rwa [← h]
  have := hp.two_le
  exact isolated_factor ha hc eq (by omega) hp (by omega) (by omega) hdv

theorem four_outer_full {a d i l y : ℕ}
    (ha : 0 < a) (hc : a.Coprime d) (eq : block a d 3 = y^l)
    (hi : i ≤ 3) :
    ∀ p : ℕ, p.Prime → ¬ p ∣ 6 → p ∣ a+i*d → l ≤ (a+i*d).factorization p := by
  intro p hp hp6 hdv
  have hne : p ≠ 2 := by intro h; apply hp6; rw [h]; decide
  have hn3 : p ≠ 3 := by intro h; apply hp6; rw [h]; decide
  have := hp.two_le
  exact isolated_factor ha hc eq hi hp (by omega) (by omega) hdv

theorem four_twice_full {a d i l y : ℕ}
    (ha : 0 < a) (hc : a.Coprime d) (eq : block a d 3 = y^l)
    (hi : i ≤ 3) :
    ∀ p : ℕ, p.Prime → ¬ p ∣ 6 → p ∣ 2*(a+i*d) → l ≤ (2*(a+i*d)).factorization p := by
  intro p hp hp6 hdv
  rw [factorization_mul (by decide : 2 ≠ 0) (show a+i*d ≠ 0 by omega), Finsupp.add_apply]
  refine le_trans (four_outer_full ha hc eq hi p hp hp6 ?_) (Nat.le_add_left _ _)
  exact (hp.dvd_mul.mp hdv).resolve_left fun h => hp6 (dvd_trans h (by decide : 2 ∣ 6))

#print axioms isolated_factor
#print axioms four_inner_full
#print axioms four_twice_full
end JSP546
