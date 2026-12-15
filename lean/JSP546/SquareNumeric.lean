import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Choose.Bounds

namespace JSP546
open Nat

theorem ten_power_lt {n : ℕ} (hn : 100 ≤ n) : n^10 < 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h1 : 100*(n+1) ≤ 101*n := by omega
    have h2 := Nat.pow_le_pow_left h1 10
    rw [mul_pow, mul_pow] at h2
    have h3 : 101^10 ≤ 100^10*2 := by decide
    apply Nat.lt_of_mul_lt_mul_left (a:=100^10)
    rw [pow_succ' 2 n, ← mul_assoc]
    exact h2.trans_lt ((Nat.mul_le_mul_right _ h3).trans_lt (Nat.mul_lt_mul_of_pos_left ih (by decide)))

private theorem envelope {n s k v : ℕ} (hn : 100 ≤ n)
    (hk : 2^v ≤ k^10) (hs : 11*n+40*s ≤ v*n) :
    n*2^n*(4^s)^2 < k^n := by
  by_contra! h
  have h1 := Nat.pow_le_pow_left h 10
  have h2 : 2^(11*n+40*s) ≤ (k^n)^10 := by
    rw [← pow_mul, mul_comm n, pow_mul]
    exact (Nat.pow_le_pow_right (by decide) hs).trans
      (by rw [pow_mul]; exact Nat.pow_le_pow_left hk n)
  have h3 := h2.trans h1
  rw [show (4:ℕ)=2^2 by decide, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
    ← pow_mul] at h3
  have h4 := Nat.mul_lt_mul_of_pos_right (ten_power_lt hn)
    (show 0 < 2^(n*10) by positivity)
  have h5 := Nat.mul_lt_mul_of_pos_right h4
    (show 0 < 2^(2*s*2*10) by positivity)
  rw [← pow_add, ← pow_add, show n+n*10+2*s*2*10 = 11*n+40*s by omega] at h5
  simp only [mul_assoc] at h3 h5
  exact (not_lt_of_ge h3) h5

theorem envelope_four {M n : ℕ} (hn : 100 ≤ n) (hm : M < 5*n) :
    n*2^n*(4^M.sqrt)^2 < 4^n := by
  apply envelope (v:=20) hn (by decide)
  have hs : 40*M.sqrt ≤ 9*n := by
    by_contra! he
    have h := Nat.pow_lt_pow_left he (by decide : (2:ℕ) ≠ 0)
    nlinarith only [h, Nat.sqrt_le' M, hm, Nat.mul_le_mul_right n hn]
  omega

theorem envelope_five {M n : ℕ} (hn : 100 ≤ n) (hm : M < 6*n) :
    n*2^n*(4^M.sqrt)^2 < 5^n := by
  apply envelope (v:=21) hn (by decide)
  have hs : 4*M.sqrt ≤ n := by
    by_contra! he
    have h := Nat.pow_lt_pow_left he (by decide : (2:ℕ) ≠ 0)
    nlinarith only [h, Nat.sqrt_le' M, hm, Nat.mul_le_mul_right n hn]
  omega

theorem envelope_six {M n : ℕ} (hn : 100 ≤ n) (hm : M^2 ≤ n^3) :
    n*2^n*(4^M.sqrt)^2 < 6^n := by
  apply envelope (v:=25) hn (by decide)
  have hs : 3*M.sqrt ≤ n := by
    by_contra! he
    have h := Nat.pow_lt_pow_left he (by decide : (4:ℕ) ≠ 0)
    have hs' := Nat.pow_le_pow_left (Nat.sqrt_le' M) 2
    nlinarith only [h,hs',hm,Nat.mul_le_mul_right (n^3) hn]
  omega

theorem three_boost {n : ℕ} (hn : 100 ≤ n) : 4^n ≤ (3^(n/6))^2 * 3^n := by
  rw [← pow_mul, ← pow_add]
  by_contra! he
  have h : (4^n)^10 ≤ (3^(n/6*2+n))^10 := by
    rw [← pow_mul, mul_comm n, pow_mul, ← pow_mul 3]
    exact (Nat.pow_le_pow_left (show 4^10 ≤ 3^13 by decide) n).trans
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega))
  exact (not_lt_of_ge h) (Nat.pow_lt_pow_left he (by decide))

#print axioms envelope_four
#print axioms envelope_five
#print axioms envelope_six
#print axioms three_boost
end JSP546
