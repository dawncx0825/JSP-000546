import JSP546.Valuations
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset Nat
namespace JSP546
noncomputable section

def block (a d n : ℕ) := ∏ i ∈ range (n+1), (a+i*d)

theorem block_pos {a : ℕ} (ha : 0 < a) (d n : ℕ) : 0 < block a d n :=
  Finset.prod_pos fun _ _ => by omega

theorem peak_large {a d n p y l : ℕ} (ha : 0 < a) (hc : a.Coprime d)
    (eq : block a d n = y^l) (hp : p ∈ (block a d n).primeFactors)
    (hn : n < p) : l ≤ peak a d n p := by
  obtain ⟨pp,dv,ne⟩ := mem_primeFactors.mp hp
  have ub := product_factorization_le (n:=n) ha hc pp
  rw [factorization_eq_zero_of_not_dvd (mt pp.dvd_factorial.mp (not_le.mpr hn)),add_zero] at ub
  have pos := pp.factorization_pos_of_dvd ne dv
  change (block a d n).factorization p ≤ _ at ub
  rw [eq, factorization_pow, Finsupp.smul_apply, smul_eq_mul] at pos ub
  exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left pos)) ub

theorem height_of_prime {a d n p y l : ℕ} (ha : 0 < a) (hc : a.Coprime d)
    (eq : block a d n = y^l) (hp : p ∈ (block a d n).primeFactors)
    (hn : n < p) : p ^ l ≤ a+n*d := by
  obtain ⟨i,hi,hei⟩ := peak_witness a d n p
  have ht := peak_large ha hc eq hp hn
  rw [hei] at ht
  have hpos : 0 < a+i*d := by omega
  exact le_trans (Nat.le_of_dvd hpos
    (((mem_primeFactors.mp hp).1.pow_dvd_iff_le_factorization hpos.ne').mpr ht))
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)

theorem product_bound {a : ℕ} (ha : 0 < a) (d n : ℕ) :
    factorial n * (a+n*d)^n ≤ n^n * block a d n := by
  have h : (∏ i ∈ range n, ((i+1)*(a+n*d))) ≤
      ∏ i ∈ range n, (n*(a+(i+1)*d)) := by
    refine Finset.prod_le_prod fun i hi => ?_
    have hi' : i+1 ≤ n := mem_range.mp hi
    rw [Nat.mul_add, Nat.mul_add n a, ← Nat.mul_assoc, Nat.mul_comm (i+1) n,
      Nat.mul_assoc n (i+1)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right a hi') _
  rw [prod_mul_distrib, prod_mul_distrib, prod_range_add_one_eq_factorial, prod_const,
    prod_const, card_range] at h
  unfold block
  rw [prod_range_succ']
  exact h.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega)))

theorem prime_logs {m : ℕ} (hm : 0 < m) :
    ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log p = Real.log m := by
  have eq : (∏ p ∈ m.primeFactors, (p:ℝ)^(m.factorization p)) = (m:ℝ) := by
    exact_mod_cast (show (∏ p ∈ m.primeFactors, p^(m.factorization p)) = m from
      Nat.prod_factorization_pow_eq_self hm.ne')
  apply_fun Real.log at eq
  rw [Real.log_prod (fun p hp => pow_ne_zero _ (Nat.cast_ne_zero.mpr
    (mem_primeFactors.mp hp).1.ne_zero))] at eq
  simpa only [Real.log_pow] using eq

theorem prime_logs_le {m : ℕ} (hm : 0 < m) (S : Finset ℕ) :
    ∑ p ∈ S, (m.factorization p : ℝ) * Real.log p ≤ Real.log m := by
  have pos (p : ℕ) : 0 ≤ (m.factorization p : ℝ) * Real.log p := by
    by_cases hz : p = 0
    · simp [hz]
    have hp : 1 ≤ p := by omega
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hp))
  refine (sum_le_sum_of_subset_of_nonneg (subset_union_left (s₁ := S) (s₂ := m.primeFactors))
    (fun p _ _ => pos p)).trans ?_
  rw [← prime_logs hm]
  exact le_of_eq (sum_subset subset_union_right (fun p _ hp => by
    have h0 : m.factorization p = 0 := by
      rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
    simp [h0])).symm

theorem peak_mass {a d n : ℕ} (ha : 0 < a) (hc : a.Coprime d) (hn : 0 < n) :
    (n:ℝ) * (Real.log (a+n*d : ℕ) - Real.log n) ≤
      ∑ p ∈ (block a d n).primeFactors, (peak a d n p : ℝ) * Real.log p := by
  have hf := factorial_pos n
  have hb := block_pos ha d n
  have he : 0 < a+n*d := by omega
  have hlog := Real.log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr (Nat.mul_pos hf (Nat.pow_pos he)))
    (Nat.cast_le.mpr (product_bound ha d n))
  simp only [Nat.cast_mul, Nat.cast_pow] at hlog
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at hlog
  have hh : Real.log (block a d n) ≤
      (∑ p ∈ (block a d n).primeFactors, (peak a d n p : ℝ) * Real.log p) +
      Real.log (factorial n) := by
    refine le_trans ?_ (add_le_add (le_refl _) (prime_logs_le hf (block a d n).primeFactors))
    rw [← prime_logs hb, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have pp := (mem_primeFactors.mp hp).1
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast pp.one_le))
    exact_mod_cast product_factorization_le (n:=n) ha hc pp
  linarith

#print axioms peak_large
#print axioms height_of_prime
#print axioms peak_mass
end
end JSP546
