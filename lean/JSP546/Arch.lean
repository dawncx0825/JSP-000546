import JSP546.Xi
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Uniform Archimedean estimate for the rational spectral test. -/
namespace JSP546
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open Real

private lemma euler_bound : 0.569 < Real.eulerMascheroniConstant := by
  have hh : (4.728:ℝ) ≤ harmonic 63 := by norm_num
  have h := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 63
  unfold Real.eulerMascheroniSeq at h
  rw [show (↑(63:ℕ):ℝ)+1 = 2^6 by norm_num, Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith [Real.log_two_lt_d9]

private lemma log_pi_bound : 1.835 < log (2*π) := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 6.28 / (2*3))
  rw [log_div (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num)] at h
  have h' := Real.log_le_log (by norm_num : (0:ℝ) < 6.28)
    (show (6.28:ℝ) ≤ 2*π by linarith [Real.pi_gt_d6])
  linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]

private theorem entropy_bound {q : ℝ} (hq : 23 ≤ q) :
    q/(q-1) * log q - log (q-1) < 0.19 := by
  have hq0 : 0 < q := by linarith
  have hd : 0 < q-1 := by linarith
  have hlog : log 24 < 3.18 := by
    rw [show (24:ℝ) = 2^3*3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
  have h₁ := Real.log_le_sub_one_of_pos (show 0 < q/24 by positivity)
  rw [Real.log_div hq0.ne' (by norm_num)] at h₁
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hq0 hd)
  rw [Real.log_div hq0.ne' hd.ne'] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ hd.le
  have h₄ : (q-1)*(q/(q-1)-1) = 1 := by field_simp; ring
  rw [h₄] at h₃
  rw [sub_lt_iff_lt_add, div_mul_eq_mul_div, div_lt_iff₀ hd]
  linarith only [hq,hlog,h₁,h₃]

theorem arch_theta {B : Band} (hlo : B.lo = 1) (hhi : 23 ≤ B.hi) :
    2*theta B < -2.21 := by
  unfold theta
  simp only [hlo, div_one]
  rw [Real.log_mul (show 2 * π ≠ 0 by positivity) (Real.exp_pos 1).ne', log_exp]
  linarith only [entropy_bound hhi, euler_bound, log_pi_bound]

theorem energy_pos {a d n : ℝ} (ha : 0 < a) (hd : 0 < d) (hn : 0 < n) :
    0 < apEnergy a d (n/2) := by
  unfold apEnergy
  positivity

theorem energy_log_le {a d n : ℝ} (ha : 0 < a) (hd : 0 < d) (hn : 0 < n) :
    log (apEnergy a d (n/2)) ≤ 2*log (a+n*d) - log n + log 2 := by
  have h : apEnergy a d (n/2) ≤ (a+n*d)^2/(n/2) := by
    unfold apEnergy
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith only [mul_pos ha (mul_pos hn hd), sq_nonneg (n*d)]
  refine (Real.log_le_log (energy_pos ha hd hn) h).trans ?_
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow,
    Real.log_div hn.ne' (by norm_num)]
  norm_num

theorem arch_upper_real {a d n : ℝ} {B : Band} (ha : 0 < a) (hd : 0 < d) (hn : 34 ≤ n)
    (hlo : B.lo = 1) (hhi : B.hi = 4*√n) :
    B.width * (log (apEnergy a d (n/2)) + 2*B.len + 4*theta B) <
      2*(1-1/(4*√n)) * (log (a+n*d) - 0.47) := by
  have hn0 : 0 < n := by linarith
  have ht : 23 ≤ B.hi := by
    rw [hhi]
    linarith [Real.le_sqrt_of_sq_le (show (23/4:ℝ)^2 ≤ n by linarith)]
  have hlen : B.len = 2*log 2 + log n/2 := by
    rw [Band.len, hlo, div_one, hhi, Real.log_mul (by norm_num) (by positivity),
      Real.log_sqrt hn0.le, show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  have hwidth : B.width = 1-1/(4*√n) := by rw [Band.width, hlo, hhi, div_one]
  rw [← hwidth, mul_assoc, mul_left_comm]
  apply mul_lt_mul_of_pos_left _ B.width_pos
  linarith only [arch_theta hlo ht, energy_log_le ha hd hn0, hlen, Real.log_two_lt_d9]

theorem arch_upper {a d n : ℕ} {B : Band} (ha : 0 < a) (hd : 0 < d) (hn : 34 ≤ n)
    (hlo : B.lo = 1) (hhi : B.hi = 4*√(n:ℝ)) :
    B.width * (log (apEnergy a d ((n:ℝ)/2)) + 2*B.len + 4*theta B) <
      2*(1-1/(4*√(n:ℝ))) * (log (a+n*d : ℕ) - 0.47) := by
  push_cast
  exact arch_upper_real (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hd)
    (by exact_mod_cast hn) hlo hhi

#print axioms arch_theta
#print axioms energy_log_le
#print axioms arch_upper
end JSP546
