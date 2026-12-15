import JSP546.Active
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace JSP546.Sharp
open Real
theorem term_lower {a d n i : ℕ} (ha : 0<a) (hn : 0<n) (hi : 0 < i) :
    log (a+n*d : ℕ) - (1 - (a:ℝ)/(a+n*d : ℕ))*(log n - log i) ≤ log (a+i*d : ℕ) := by
  let M := (a:ℝ) + n*d
  have hm : 0 < M := by unfold M; positivity
  have hn' : (0:ℝ) < n := by positivity
  have hi' : (0:ℝ) < i := by positivity
  have h1 : 0 ≤ (a:ℝ)/M := by positivity
  have h2 : 0 ≤ 1-(a:ℝ)/M := sub_nonneg.mpr ((div_le_one hm).mpr
    (le_add_of_nonneg_right (by positivity)))
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1:ℝ) ∈ Set.Ioi (0:ℝ) from (zero_lt_one : (0:ℝ) < 1))
    (show (i:ℝ)/n ∈ Set.Ioi (0:ℝ) from div_pos hi' hn') h1 h2 (by ring)
  simp only [smul_eq_mul,log_one,mul_zero,zero_add,mul_one,log_div hi'.ne' hn'.ne'] at h
  have he : (a:ℝ)/M + (1-a/M)*(i/n) = (a+i*d)/M := by
    field_simp
    unfold M
    ring
  rw [he,log_div (by positivity) hm.ne'] at h
  push_cast
  change log M - (1-(a:ℝ)/M)*(log n-log i) ≤ _
  linarith only [h]
#print axioms term_lower
end JSP546.Sharp
