import JSP546.Mass
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Choose.Central

/-! Divisibility of a putative square root by means of the maximal valuations. -/
open Nat Chebyshev
namespace JSP546

theorem half_factorial {n : ℕ} (hn : 0 < n) :
    ∃ D ≤ n*2^n, n ! = ((n/2)!)^2*D := by
  let m := n/2
  have hm : 2*m ≤ n := by unfold m; omega
  have hc : (2*m)! = (m !)^2 * centralBinom m := by
    have h := Nat.add_choose_mul_factorial_mul_factorial m m
    rw [two_mul, centralBinom_eq_two_mul_choose, two_mul, ← h]
    ring
  have hu : centralBinom m ≤ 2^n := by
    apply (centralBinom_le_four_pow m).trans
    rw [show (4:ℕ) = 2^2 by decide, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hm
  by_cases e : n = 2*m
  · exact ⟨centralBinom m, hu.trans (Nat.le_mul_of_pos_left _ hn), by
      change n ! = (m !)^2 * centralBinom m
      exact (congrArg factorial e).trans hc⟩
  · have he : n = 2*m+1 := by unfold m at *; omega
    refine ⟨n*centralBinom m, Nat.mul_le_mul_left _ hu, ?_⟩
    change n ! = (m !)^2 * (n*centralBinom m)
    rw [he, factorial_succ, hc]
    ring

theorem square_dvd_lcm {a d n y : ℕ} (ha : 0 < a) (hc : a.Coprime d)
    (eq : block a d n = y^2) :
    y * (n/2)! ∣ n ! * Nat.lcmUpto (Nat.sqrt (a+n*d)) := by
  have hy : y ≠ 0 := by
    rintro rfl
    have hb := block_pos ha d n
    rw [eq] at hb
    norm_num at hb
  have hn := (factorial_pos n).ne'
  have hm := (factorial_pos (n/2)).ne'
  rw [← factorization_prime_le_iff_dvd (mul_ne_zero hy hm)
    (mul_ne_zero hn (lcmUpto_ne_zero _))]
  intro p hp
  rw [factorization_mul hy hm, factorization_mul hn (lcmUpto_ne_zero _),
    Finsupp.add_apply, Finsupp.add_apply, factorization_lcmUpto _ hp]
  have hhalf : 2 * ((n/2)!).factorization p ≤ (n !).factorization p := by
    have hd : (n/2)! * (n/2)! ∣ n ! :=
      dvd_trans (factorial_mul_factorial_dvd_factorial_add _ _) (factorial_dvd_factorial (show n/2+n/2 ≤ n by omega))
    have h := (Nat.factorization_le_iff_dvd (mul_ne_zero hm hm) hn).mpr hd p
    rwa [factorization_mul hm hm, Finsupp.add_apply, ← two_mul] at h
  have hb := product_factorization_le (n:=n) ha hc hp
  change (block a d n).factorization p ≤ _ at hb
  rw [eq, factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hb
  have hl : peak a d n p / 2 ≤ p.log (Nat.sqrt (a+n*d)) := by
    apply Nat.le_log_of_pow_le hp.one_lt
    apply Nat.le_sqrt'.mpr
    rw [← pow_mul]
    obtain ⟨i,hi,hei⟩ := peak_witness a d n p
    have hpos : 0 < a+i*d := by omega
    refine (Nat.le_of_dvd hpos ((hp.pow_dvd_iff_le_factorization hpos.ne').mpr ?_)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right d hi) a)
    omega
  omega

#print axioms half_factorial
#print axioms square_dvd_lcm
end JSP546
