import JSP546.SquareDivisibility
import JSP546.Bertrand
import JSP546.LcmBound

/-! Small-height squares among consecutive factors. -/
open Nat Finset
namespace JSP546

private theorem upper_square {a d n y : ℕ} (ha : 0 < a) (hc : a.Coprime d)
    (hn : 0 < n) (eq : block a d n = y^2) :
    block a d n ≤ n ! * (n*2^(n+4*Nat.sqrt (a+n*d))) := by
  let k := Nat.sqrt (a+n*d)
  have h₁ := Nat.le_of_dvd (Nat.mul_pos (factorial_pos n) (lcmUpto_pos _))
    (square_dvd_lcm ha hc eq)
  have h₂ := Nat.pow_le_pow_left (h₁.trans (Nat.mul_le_mul_left _ (lcmUpto_le_four_pow k))) 2
  obtain ⟨D,hD,hF⟩ := half_factorial hn
  rw [eq]
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (factorial_pos (n/2)) 2)
  rw [← mul_pow]
  refine h₂.trans ?_
  have hpow : (4^k)^2 = 2^(4*k) := by
    rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, ← pow_mul, show 2*(k*2) = 2^2*k by ring]
  calc
    _ = n ! * (D * (4^k)^2) * ((n/2)!)^2 := by
      rw [hF]
      ring
    _ ≤ n ! * (n * 2^n * (4^k)^2) * ((n/2)!)^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hD))
    _ = _ := by rw [hpow, pow_add, mul_assoc n]

private theorem central_lower {a n : ℕ} (hn : 100 ≤ n) (ha : n ≤ a) :
    n ! * 4^n < block a 1 n := by
  have h : block n 1 n ≤ block a 1 n :=
    Finset.prod_le_prod fun _ _ => Nat.add_le_add_right ha _
  apply lt_of_lt_of_le _ h
  unfold block
  simp only [mul_one]
  rw [prod_range_succ', Nat.add_zero]
  have hpr : (∏ i ∈ range n, (n+(i+1))) = (n+1).ascFactorial n := by
    rw [ascFactorial_eq_prod_range]
    exact prod_congr rfl fun i hi => by omega
  rw [hpr, ascFactorial_eq_factorial_mul_choose, ← two_mul,
    ← centralBinom_eq_two_mul_choose]
  calc
    _ < n ! * (n*centralBinom n) :=
      Nat.mul_lt_mul_of_pos_left (four_pow_lt_mul_centralBinom n (by omega)) (factorial_pos n)
    _ = _ := by ring

private theorem consecutive_lower {a n : ℕ} (ha : 4*n ≤ a) :
    n ! * (n*5^n) ≤ block a 1 n := by
  have h : (∏ i ∈ range n, (i+1)*5) ≤ ∏ i ∈ range n, (a+(i+1)) := by
    refine Finset.prod_le_prod fun i hi => ?_
    have h' := mem_range.mp hi
    omega
  rw [prod_mul_distrib, prod_range_add_one_eq_factorial, prod_const, card_range] at h
  unfold block
  simp only [mul_one]
  rw [prod_range_succ', Nat.add_zero]
  exact le_trans (by ring_nf; exact le_rfl : n ! * (n*5^n) ≤ n ! * 5^n*n)
    (Nat.mul_le_mul h (by omega))

private theorem ten_mul_pow {t : ℕ} (ht : 10 ≤ t) : 10*t ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih => rw [pow_succ]; omega

private theorem near_pow {n k : ℕ} (hn : 100 ≤ n) (hk : k^2 ≤ 5*n) :
    n * 2^(n+4*k) ≤ 4^n := by
  have hk' : 40*k ≤ 9*n := by
    by_contra! he
    have h := Nat.pow_lt_pow_left he (by decide : (2:ℕ) ≠ 0)
    nlinarith
  have h : n ≤ 2^(n-4*k) :=
    le_trans (by omega : n ≤ 10*(n-4*k)) (ten_mul_pow (by omega))
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [← pow_add, show n-4*k+(n+4*k) = 2*n by omega, pow_mul]
  exact le_rfl

private theorem far_pow {n k : ℕ} (hn : 100 ≤ n) (hk : (k^2)^2 ≤ n^3) :
    2^(n+4*k) < 5^n := by
  have hk' : 25*k ≤ 8*n := by
    by_contra! he
    have h := Nat.pow_lt_pow_left he (by decide : (4:ℕ) ≠ 0)
    have hu := Nat.mul_le_mul_right (n^3) hn
    linarith only [hu,h,hk,Nat.zero_le (n^3)]
  apply lt_of_pow_lt_pow_left₀ 25 (by positivity)
  rw [← pow_mul, ← pow_mul]
  calc
    _ ≤ 2^(57*n) := Nat.pow_le_pow_right (by decide) (by omega)
    _ < 5^(n*25) := by
      rw [pow_mul, Nat.mul_comm n, pow_mul]
      exact Nat.pow_lt_pow_left (by norm_num) (by omega)

theorem consecutive_low_square {a n y : ℕ} (hn : 100 ≤ n) (ha : n ≤ a)
    (hM : (a+n)^2 ≤ n^3) :
    block a 1 n ≠ y^2 := by
  intro eq
  have h := upper_square (by omega : 0 < a) (coprime_one_right a) (by omega) eq
  rw [mul_one] at h
  have hk := Nat.sqrt_le' (a+n)
  by_cases h5 : a+n ≤ 5*n
  · exact (central_lower hn ha).not_ge (h.trans
      (Nat.mul_le_mul_left _ (near_pow hn (hk.trans h5))))
  · have hl := far_pow hn ((Nat.pow_le_pow_left hk 2).trans hM)
    exact (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hl (by omega : 0 < n))
      (factorial_pos n)).not_ge ((consecutive_lower (by omega : 4*n ≤ a)).trans h)

theorem double_height_of_one {a n y : ℕ} (ha : 0 < a) (hn : 100 ≤ n)
    (eq : block a 1 n = y^2) :
    2 * Real.log (2*(n:ℝ)) ≤ Real.log (a+n*1 : ℕ) := by
  have hb : n^3 < (a+n*1)^2 := by
    by_contra! he
    rw [mul_one] at he
    by_cases ha' : a ≤ n+1
    · exact consecutive_small ha (by omega) ha' (by decide) eq
    exact consecutive_low_square hn (by omega) he eq
  obtain ⟨p,hp,hlt⟩ := prime_of_height ha (coprime_one_right a) (by omega) hb
  simpa only [Nat.cast_ofNat] using
    double_height ha (coprime_one_right a) (.inr ⟨le_rfl,hn⟩) eq hp hlt

#print axioms consecutive_low_square
#print axioms double_height_of_one
end JSP546
