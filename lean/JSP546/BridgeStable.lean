import JSP546.BridgeFinal

/-! Scalar estimates used for spectral stability. -/
namespace JSP546
open Real

theorem bridge_mass {n : ℕ} {H : ℝ} (hn : 34 ≤ n)
    (hH : 2 * log (2*(n:ℝ)) ≤ H) :
    0.3*(n:ℝ)*H ≤ (n:ℝ)*(H-log n)-θ n := by
  have hnr : (34:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0:ℝ) < n := by linarith
  have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 2^6)
    (show (2:ℝ)^6 ≤ 2*(n:ℝ) by linarith)
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have hl : log n ≤ log (2*(n:ℝ)) :=
    Real.log_le_log hpos (by linarith)
  have hg : 0.3*H ≤ H-log n-1.4 := by linarith [Real.log_two_gt_d9]
  linarith only [mul_le_mul_of_nonneg_left hg hpos.le, θ_global n]

theorem bridge_stability {n : ℕ} {H : ℝ} (hn : 34 ≤ n)
    (hH : 2 * log (2*(n:ℝ)) ≤ H) :
    1 ≤ (0.433*(0.3*(n:ℝ)*H)/√(n:ℝ) - H/√(n:ℝ))/2 := by
  have hnr : (34:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0:ℝ) < n := by linarith
  have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 2^6)
    (show (2:ℝ)^6 ≤ 2*(n:ℝ) by linarith)
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have h₈ : 8 ≤ H := by linarith [Real.log_two_gt_d9]
  have hs : 0 < √(n:ℝ) := Real.sqrt_pos.mpr hpos
  have hs5 : 5 ≤ √(n:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have hx : 2*√(n:ℝ) ≤ (0.433*0.3*(n:ℝ)-1)*8 := by
    nlinarith [Real.sq_sqrt hpos.le, sq_nonneg (√(n:ℝ)-5)]
  have hy := mul_le_mul_of_nonneg_left h₈
    (show 0 ≤ 0.433*0.3*(n:ℝ)-1 by linarith)
  rw [← sub_div, le_div_iff₀ (by norm_num : (0:ℝ) < 2), le_div_iff₀ hs]
  linarith only [hx,hy]

#print axioms bridge_mass
#print axioms bridge_stability
end JSP546
