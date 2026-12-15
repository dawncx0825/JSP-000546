import JSP546.Score
import JSP546.PiBound

namespace JSP546
open Finset Nat

theorem height_of_divisor {a d n y l p : ℕ}
    (ha : 0 < a) (hc : a.Coprime d) (eq : block a d n = y^l)
    (hp : p ∈ (block a d n).primeFactors) (hn : n < p)
    {x : ℝ} (hx : 0 < x) (hxp : x ≤ p) :
    (l:ℝ) * Real.log x ≤ Real.log (a+n*d : ℕ) := by
  rw [← Real.log_pow]
  apply Real.log_le_log (pow_pos hx _)
  refine le_trans (pow_le_pow_left₀ hx.le hxp _) ?_
  exact_mod_cast height_of_prime ha hc eq hp hn

theorem double_prime {a d n l : ℕ} (ha : 0 < a) (hc : a.Coprime d)
    (hl : (3 ≤ l ∧ 34 ≤ n) ∨ (2 ≤ l ∧ 100 ≤ n))
    (hH : (l:ℝ) * Real.log n ≤ Real.log (a+n*d : ℕ)) :
    ∃ p ∈ (block a d n).primeFactors, 2*n < p := by
  by_contra! he
  let H := Real.log (a+n*d : ℕ)
  have Hpos : 0 < H := by
    refine lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (by omega : 0 < l))
      (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))) hH
  have Lpos : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have subs : (block a d n).primeFactors ⊆ (range (2*n+1)).filter Nat.Prime :=
    fun p hp => mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (he p hp)),(mem_primeFactors.mp hp).1⟩
  have ub : (n:ℝ)*(H-Real.log n) ≤ (((range (2*n+1)).filter Nat.Prime).card:ℝ)*H := by
    refine (peak_mass ha hc (by omega : 0 < n)).trans ?_
    calc
      _ ≤ ∑ _p ∈ (block a d n).primeFactors, H :=
        sum_le_sum fun p hp => peak_le_height ha (mem_primeFactors.mp hp).1
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card subs)) Hpos.le
  rcases hl with ⟨hl,hn⟩|⟨hl,hn⟩
  · have hpi : 3*(((range (2*n+1)).filter Nat.Prime).card:ℝ) < 2*n := by
      exact_mod_cast pi_three n hn
    have h3 : 3*Real.log n ≤ H := le_trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hl) Lpos) hH
    linarith only [mul_lt_mul_of_pos_right hpi Hpos, ub,
      mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α:=ℝ) n)]
  · have hpi : 2*(((range (2*n+1)).filter Nat.Prime).card:ℝ) < n := by
      exact_mod_cast pi_two n hn
    have h2 : 2*Real.log n ≤ H := le_trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hl) Lpos) hH
    linarith only [mul_lt_mul_of_pos_right hpi Hpos, ub,
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) n)]

theorem double_height {a d n l y p : ℕ} (ha : 0 < a) (hc : a.Coprime d)
    (hl : (3 ≤ l ∧ 34 ≤ n) ∨ (2 ≤ l ∧ 100 ≤ n))
    (eq : block a d n = y^l) (hp : p ∈ (block a d n).primeFactors) (hn : n < p) :
    (l:ℝ) * Real.log (2*(n:ℝ)) ≤ Real.log (a+n*d : ℕ) := by
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨q,hq,hqn⟩ := double_prime ha hc hl
    (height_of_divisor ha hc eq hp hn hn0 (Nat.cast_le.mpr hn.le))
  exact height_of_divisor ha hc eq hq (by omega) (by positivity) (by exact_mod_cast hqn.le)

#print axioms double_height
end JSP546
