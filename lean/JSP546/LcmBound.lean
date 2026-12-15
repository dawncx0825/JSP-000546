import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Choose.Bounds

namespace JSP546
open Nat Finset

theorem lcmUpto_dvd_split (n : ℕ) :
    lcmUpto n ∣ lcmUpto (n-n/2) * n.choose (n/2) := by
  have h := Nat.div_le_self n 2
  rw [← factorization_prime_le_iff_dvd (lcmUpto_ne_zero n)
    (Nat.mul_ne_zero (lcmUpto_ne_zero _) (choose_ne_zero h))]
  intro p hp
  rw [Nat.factorization_mul (lcmUpto_ne_zero _) (choose_ne_zero h), Finsupp.add_apply,
    factorization_lcmUpto n hp, factorization_lcmUpto _ hp,
    factorization_choose hp h (Nat.lt_succ_self _)]
  have subs : Ico (p.log (n-n/2)+1) (p.log n+1) ⊆
      {i ∈ Ico 1 (p.log n+1) | p ^ i ≤ n/2 % p ^ i + (n-n/2) % p ^ i} := by
    intro i hi
    obtain ⟨lo,hi⟩ := mem_Ico.mp hi
    have h1 := Nat.lt_pow_of_log_lt hp.one_lt (show p.log (n-n/2) < i by omega)
    have h2 : p^i ≤ n := by
      have hn : n ≠ 0 := by
        intro he
        subst n
        simp at lo hi
        omega
      exact Nat.pow_le_of_le_log hn (by omega)
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,hi⟩, ?_⟩
    rw [Nat.mod_eq_of_lt (by omega : n/2 < p^i), Nat.mod_eq_of_lt h1]
    omega
  have hc := card_le_card subs
  rw [Nat.card_Ico] at hc
  simp only [Nat.succ_eq_add_one]
  omega

theorem lcmUpto_le_four_pow (n : ℕ) : lcmUpto n ≤ 4^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n ≤ 1
    · interval_cases n <;> decide
    have h := Nat.div_le_self n 2
    have hu := Nat.le_of_dvd (Nat.mul_pos (lcmUpto_pos _) (choose_pos h)) (lcmUpto_dvd_split n)
    have hc : n.choose (n/2) ≤ 2^(n-1) := by
      simpa only [show n-1+1 = n by omega] using choose_succ_le_two_pow (n-1) (n/2)
    refine hu.trans ((Nat.mul_le_mul (ih (n-n/2) (by omega)) hc).trans ?_)
    rw [show 4=2^2 by rfl, ← pow_mul, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)

#print axioms lcmUpto_le_four_pow
end JSP546
