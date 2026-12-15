import JSP546.Mass
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum.Prime
open Finset Nat
noncomputable section
namespace JSP546

def score (m : ℕ) : ℝ := Real.sqrt ((m:ℝ)^2-1)-(m:ℝ)/2

def massPrimes (a d n : ℕ) :=
  (block a d n).primeFactors.filter fun p => 7 < p ∧ 2 ≤ peak a d n p

def totalScore (a d n : ℕ) :=
  ∑ p ∈ massPrimes a d n, score (peak a d n p) * Real.log p

theorem score_two {m : ℕ} (hm : 2 ≤ m) :
    (0.36:ℝ)*m ≤ score m := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  rw [score, le_sub_iff_add_le]
  apply Real.le_sqrt_of_sq_le
  nlinarith

theorem score_three {m : ℕ} (hm : 3 ≤ m) :
    (0.44:ℝ)*m ≤ score m := by
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  rw [score, le_sub_iff_add_le]
  apply Real.le_sqrt_of_sq_le
  nlinarith

private lemma charge (m : ℕ) (c : ℝ) (hc : c = 0.44 ∨ c = 0.36) :
    c*m ≤ (if 2 ≤ m then score m else 0) + c := by
  by_cases ht : 2 ≤ m
  · rw [ite_eq_left ht]
    rcases hc with rfl|rfl
    · by_cases h3 : 3 ≤ m
      · linarith [score_three h3]
      · have e : m = 2 := by omega
        subst m
        have h := score_two (m:=2) le_rfl
        norm_num at h ⊢
        linarith
    · linarith [score_two ht]
  · rw [ite_eq_right ht]
    have hm : (m:ℝ) ≤ 1 := by exact_mod_cast (show m ≤ 1 by omega)
    rcases hc with rfl|rfl <;> linarith

theorem peak_le_height {a d n p : ℕ} (ha : 0 < a) (hp : p.Prime) :
    (peak a d n p : ℝ)*Real.log p ≤ Real.log (a+n*d : ℕ) := by
  obtain ⟨i,hi,hei⟩ := peak_witness a d n p
  have hpos : 0 < a+i*d := by omega
  have h1 : p^peak a d n p ≤ a+n*d := by
    apply le_trans (Nat.le_of_dvd hpos _)
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _
    exact (hp.pow_dvd_iff_le_factorization hpos.ne').mpr hei.le
  rw [← Real.log_pow]
  apply Real.log_le_log (pow_pos (Nat.cast_pos.mpr hp.pos) _)
  exact_mod_cast h1

def smallTail (n : ℕ) :=
  (range (n+1)).filter (fun p => Nat.Prime p ∧ 7 < p)

private lemma first_four {p : ℕ} (hp : p.Prime) (hle : p ≤ 7) :
    p ∈ ({2,3,5,7} : Finset ℕ) := by
  interval_cases p <;> first | decide | norm_num at hp

set_option maxHeartbeats 800000 in
theorem score_lower {a d n y l : ℕ} {c : ℝ}
    (ha : 0 < a) (hc : a.Coprime d) (hn : 0 < n)
    (eq : block a d n = y^l)
    (hcase : (c = 0.44 ∧ 3 ≤ l) ∨ (c = 0.36 ∧ 2 ≤ l)) :
    c*(((n:ℝ)-4)*Real.log (a+n*d : ℕ) - n*Real.log n -
       ∑ p ∈ smallTail n, Real.log p) ≤ totalScore a d n := by
  let S := (block a d n).primeFactors
  let I : Finset ℕ := {2,3,5,7}
  let H := Real.log (a+n*d : ℕ)
  have c0 : 0 ≤ c := by rcases hcase with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num
  have H0 : 0 ≤ H := Real.log_nonneg (by exact_mod_cast (show 1 ≤ a+n*d by omega))
  have aux (p : ℕ) (h : p ∈ S) :
      c*((peak a d n p : ℝ)*Real.log p) ≤
      (if 7 < p ∧ 2 ≤ peak a d n p then score (peak a d n p)*Real.log p else 0)
        + c*(if p ∈ I then H else 0) + c*(if p ∈ smallTail n then Real.log p else 0) := by
    have hp := (mem_primeFactors.mp h).1
    have lp := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp.one_le)
    by_cases h₇ : 7 < p
    · have hnI : p ∉ I := by simp [I]; omega
      simp only [h₇, true_and, ite_eq_right hnI, mul_zero, add_zero]
      by_cases hpn : p ≤ n
      · have ht : p ∈ smallTail n :=
          mem_filter.mpr ⟨mem_range.mpr (by omega),hp,h₇⟩
        rw [ite_eq_left ht]
        have z := charge (peak a d n p) c (hcase.imp And.left And.left)
        simpa only [add_mul, mul_assoc, ite_mul, zero_mul] using mul_le_mul_of_nonneg_right z lp
      · have ht : p ∉ smallTail n := by simp [smallTail]; omega
        have hm := peak_large ha hc eq h (by omega)
        have hm' : 2 ≤ peak a d n p := by rcases hcase with h|h <;> omega
        rw [ite_eq_left hm', ite_eq_right ht, mul_zero, add_zero, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ lp
        rcases hcase with ⟨rfl,hl⟩ | ⟨rfl,hl⟩
        · exact score_three (hl.trans hm)
        · exact score_two hm'
    · have hI : p ∈ I := first_four hp (by omega)
      have ht : p ∉ smallTail n := fun h => h₇ (mem_filter.mp h).2.2
      simp only [h₇, false_and, ite_false, ite_eq_left hI, ite_eq_right ht, mul_zero, zero_add, add_zero]
      exact mul_le_mul_of_nonneg_left (peak_le_height ha hp) c0
  have hsum := sum_le_sum aux
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← sum_filter, ← sum_filter, ← sum_filter] at hsum
  have hI : (∑ _p ∈ S.filter (· ∈ I), H) ≤ 4*H := by
    have hh : (S.filter (· ∈ I)).card ≤ 4 :=
      le_trans (card_le_card (show S.filter (· ∈ I) ⊆ I from fun _ h => (mem_filter.mp h).2))
        (by decide)
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) H0
  have ht : (∑ p ∈ S.filter (· ∈ smallTail n), Real.log p) ≤ ∑ p ∈ smallTail n, Real.log p :=
    sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
      (fun p h _ => Real.log_nonneg (by exact_mod_cast (mem_filter.mp h).2.1.one_le))
  have htot := (mul_le_mul_of_nonneg_left (peak_mass ha hc hn) c0).trans hsum
  change c*((n:ℝ)*(H-Real.log n)) ≤ totalScore a d n + _ + _ at htot
  change c*(((n:ℝ)-4)*H-n*Real.log n-_) ≤ _
  linarith only [htot, mul_le_mul_of_nonneg_left hI c0, mul_le_mul_of_nonneg_left ht c0]

#print axioms score_lower
end JSP546
