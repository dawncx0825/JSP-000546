import JSP546.BridgeFinal
import JSP546.Arch

/-! Scalar inequalities for a large-height progression in a bounded length range. -/
namespace JSP546
open Real

private lemma log_twenty : log 20 < 3 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<20^2/(2^4*3^3))
  rw [log_div (by norm_num) (by norm_num),log_mul (by norm_num) (by norm_num),log_pow,log_pow,log_pow] at h
  norm_num at h
  linarith [log_two_lt_d9,log_three_lt_d9]

private theorem log_linear {x : ℝ} (hx : 0 < x) : log x ≤ 2 + x/20 := by
  have h := log_le_sub_one_of_pos (by positivity : (0:ℝ)<x/20)
  rw [log_div hx.ne' (by norm_num)] at h
  linarith [log_twenty]

def LargeRange (n : ℕ) (H : ℝ) : Prop :=
  19 ≤ n ∧ n ≤ 99 ∧ ((n = 19 ∧ 190 ≤ H) ∨ (20 ≤ n ∧ (100 ≤ H ∨ (34 ≤ n ∧ 24 ≤ H))))

theorem large_basic {n : ℕ} {H : ℝ} (hr : LargeRange n H) :
    0 < n ∧ (19:ℝ) ≤ n ∧ 24 ≤ H ∧
      (n:ℝ)*H/2 ≤ (n:ℝ)*(H-log n)-θ n := by
  obtain ⟨hn,hN,hH⟩ := hr
  have hH' : 24 ≤ H := by rcases hH with h|⟨_,h|h⟩ <;> linarith
  have hn' : (19:ℝ) ≤ n := by exact_mod_cast hn
  have hN' : (n:ℝ) ≤ 99 := by exact_mod_cast hN
  have hn0 : (0:ℝ)<n := by linarith
  refine ⟨by omega,hn',hH',?_⟩
  have hh : 1.4 ≤ H/2 - log n := by linarith [log_linear hn0]
  linarith only [θ_global n,mul_le_mul_of_nonneg_left hh hn0.le]

private theorem linear_height {x H : ℝ} (hx : 20 ≤ x) (hX : x ≤ 99)
    (hr : 100 ≤ H ∨ 34 ≤ x ∧ 24 ≤ H) :
    (2*√x-0.5)*H ≤ 0.445*x*H - 0.507591*(x*log x+1.4*x) := by
  have h0 : 0<x := by linarith
  have hl := mul_le_mul_of_nonneg_left (log_linear h0) h0.le
  have hsq := Real.sq_sqrt h0.le
  rcases hr with h|⟨hn,h⟩
  · have h1 : 2*√x ≤ 0.224*x+4.465 := by
      linarith only [hsq,sq_nonneg (0.224*√x-1)]
    have h₂ : 0 ≤ 0.445*x-(2*√x-0.5) := by linarith
    linarith only [hx,h1,hl,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hX),
      mul_le_mul_of_nonneg_left h h₂]
  · have h1 : 2*√x ≤ 0.172*x+5.82 := by
      linarith only [hsq,sq_nonneg (0.172*√x-1)]
    have h₂ : 0 ≤ 0.445*x-(2*√x-0.5) := by linarith
    linarith only [hn,h1,hl,mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hX),
      mul_le_mul_of_nonneg_left h h₂]

theorem large_scalar {n : ℕ} {H : ℝ} (hr : LargeRange n H) :
    (2*√(n:ℝ)-0.5)*H ≤ 0.507591*((n:ℝ)*(H-log n)-θ n) +
      0.6495*H*(((n:ℝ)^2-1)/(6*n)-((n:ℝ)+1)/4) := by
  obtain ⟨_,hn,hH,-⟩ := large_basic hr
  have h0 : (0:ℝ)<n := by linarith
  rcases hr.2.2 with ⟨rfl,h190⟩|⟨h20,hrest⟩
  · have hs : √(19:ℝ) ≤ 4.359 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hθ := θ_global 19
    have hlog := log_linear (show (0:ℝ)<19 by norm_num)
    norm_num only [Nat.cast_ofNat] at hθ ⊢
    linarith only [hθ,hlog,h190,mul_le_mul_of_nonneg_right hs (show 0 ≤ H by linarith)]
  have hn20 : (20:ℝ) ≤ n := by exact_mod_cast h20
  have h := linear_height hn20 (by exact_mod_cast hr.2.1)
    (hrest.imp id fun h => ⟨by exact_mod_cast h.1,h.2⟩)
  have h1 : -(0.507591-0.445)*(n:ℝ) ≤ 0.6495*(((n:ℝ)^2-1)/(6*n)-((n:ℝ)+1)/4) := by
    field_simp
    nlinarith
  linarith only [h,θ_global n,mul_le_mul_of_nonneg_left h1 (show 0≤H by linarith)]

#print axioms large_scalar
end JSP546

namespace JSP546.LargeArch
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

private theorem entropy_bound {q : ℝ} (hq : 17 ≤ q) :
    q/(q-1) * log q - log (q-1) < 0.30 := by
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

theorem arch_theta {B : Band} (hlo : B.lo = 1) (hhi : 17 ≤ B.hi) :
    2*theta B < -2.10 := by
  unfold theta
  simp only [hlo, div_one]
  rw [Real.log_mul (show 2 * π ≠ 0 by positivity) (Real.exp_pos 1).ne', log_exp]
  linarith only [entropy_bound hhi, euler_bound, log_pi_bound]

theorem arch_upper_real {a d n : ℝ} {B : Band} (ha : 0 < a) (hd : 0 < d) (hn : 19 ≤ n)
    (hlo : B.lo = 1) (hhi : B.hi = 4*√n) :
    B.width * (log (apEnergy a d (n/2)) + 2*B.len + 4*theta B) <
      2*(1-1/(4*√n)) * (log (a+n*d)) := by
  have hn0 : 0 < n := by linarith
  have ht : 17 ≤ B.hi := by
    rw [hhi]
    linarith [Real.le_sqrt_of_sq_le (show (17/4:ℝ)^2 ≤ n by linarith)]
  have hlen : B.len = 2*log 2 + log n/2 := by
    rw [Band.len, hlo, div_one, hhi, Real.log_mul (by norm_num) (by positivity),
      Real.log_sqrt hn0.le, show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  have hwidth : B.width = 1-1/(4*√n) := by rw [Band.width, hlo, hhi, div_one]
  rw [← hwidth, mul_assoc, mul_left_comm]
  apply mul_lt_mul_of_pos_left _ B.width_pos
  linarith only [arch_theta hlo ht, energy_log_le ha hd hn0, hlen, Real.log_two_lt_d9]

theorem arch_upper {a d n : ℕ} {B : Band} (ha : 0 < a) (hd : 0 < d) (hn : 19 ≤ n)
    (hlo : B.lo = 1) (hhi : B.hi = 4*√(n:ℝ)) :
    B.width * (log (apEnergy a d ((n:ℝ)/2)) + 2*B.len + 4*theta B) <
      2*(1-1/(4*√(n:ℝ))) * (log (a+n*d : ℕ)) := by
  push_cast
  exact arch_upper_real (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hd)
    (by exact_mod_cast hn) hlo hhi

#print axioms arch_upper
end JSP546.LargeArch
