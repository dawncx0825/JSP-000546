import JSP546.OddScalar
namespace JSP546.OddSharp
open Real Finset JSP546.Sharp

theorem certify {n N C j : ℕ} {W D : ℕ → ℕ} (hn : 0<n) (hj : 12 ≤ j) (ht : Table n N C j W D)
    (h : (∀ i ≤ n, 27^2*(3*W i+2000)^4*(n^2+4*(2*i-n+(n-2*i))^2) ≤ 4*n^2*3000^4*32^2) ∧
      (∀ p ≤ N, Nat.Prime p → ∀ t ≤ n, Loss n W p t ≤ D p)) : Cert n N W D (j*log 2) := by
  refine ⟨h.1,h.2,?_⟩
  intro H hH x hx hx'
  obtain ⟨hr,hs,h0,h1,hb,hq⟩ := ht
  let S := total (fun i => W (i+1)) n
  let B := total (fun i => W (i+1)*price n (i+1)) n
  let Q := total (fun p => if Nat.Prime p then D p * price p 1 else 0) (N+1)
  have cr : 1000*(2*√(n:ℝ)-2/3) ≤ C := by
    have hh : (6000:ℝ)^2*n ≤ (3*(C:ℝ)+2000)^2 := by exact_mod_cast hr
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg n),Real.sqrt_nonneg (n:ℝ)]
  have hp : 0 ≤ H-0.77+x := by
    have hh := mul_le_mul_of_nonneg_right (show (12:ℝ) ≤ j by exact_mod_cast hj)
      (show 0 ≤ log 2 by linarith [log_two_gt_d9])
    linarith [log_two_gt_d9]
  apply (mul_le_mul_of_nonneg_right cr hp).trans
  apply (numerical (C:=C) (S:=S) (B:=B) (Q:=Q) hH hx hx' (by positivity)
    (by exact_mod_cast hs) (by exact_mod_cast h0) (by exact_mod_cast h1)).trans
  apply sub_le_sub
  · unfold S B
    rw [total_eq,total_eq,sum_mul,sum_mul,mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro i hi
    have hij := of_decide_eq_true ((List.all_eq_true.mp hb) i
      (List.mem_range.mpr (mem_range.mp hi)))
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (price_log hn (Nat.succ_pos i) hij) (sub_nonneg.mpr hx')) (Nat.cast_nonneg (W (i+1)) : (0:ℝ)≤_)
    simp only [Nat.cast_mul]
    linarith only [hh]
  · unfold Q
    rw [total_eq,sum_mul,Finset.sum_filter]
    apply sum_le_sum
    intro p hmem
    by_cases hpr : p.Prime
    · simp only [if_pos hpr,Nat.cast_mul]
      have hpq := of_decide_eq_true ((List.all_eq_true.mp hq) p
        (List.mem_range.mpr (mem_range.mp hmem)))
      have hlog := price_log hpr.pos (by decide : 0<1) hpq
      simp only [Nat.cast_one,Real.log_one,sub_zero] at hlog
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
    · simp [hpr]

#print axioms certify
end JSP546.OddSharp
