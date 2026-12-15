import JSP546.SharpDef
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp

namespace JSP546.Sharp
open Real Finset

def price (b a : ℕ) := (b^100/a^100).log2 + 1

def total (f : ℕ → ℕ) (n : ℕ) : ℕ := ((List.range n).map f).sum

theorem total_eq (f : ℕ → ℕ) (n : ℕ) : (total f n : ℝ) = ∑ i ∈ range n, (f i : ℝ) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    unfold total at *
    rw [List.range_succ,List.map_append,List.sum_append,Nat.cast_add,ih,sum_range_succ]
    simp

def Table (n N C : ℕ) (W D : ℕ → ℕ) : Prop :=
  let S := total (fun i => W (i+1)) n
  let B := total (fun i => W (i+1)*price n (i+1)) n
  let Q := total (fun p => if Nat.Prime p then D p * price p 1 else 0) (N+1)
  (6000^2*n ≤ (3*C+2000)^2) ∧ C ≤ S ∧
  1335*C+B+Q ≤ 1335*S+129*C ∧ 1350*C+Q ≤ 1335*S ∧
  ((List.range n).all fun i => decide (n^100 ≤ 2^price n (i+1)*(i+1)^100)) = true ∧
  ((List.range (N+1)).all fun p => decide (p^100 ≤ 2^price p 1 * 1^100)) = true

instance (n N C : ℕ) (W D : ℕ → ℕ) : Decidable (Table n N C W D) := by
  unfold Table
  dsimp only
  infer_instance

theorem price_log {b a : ℕ} (hb : 0<b) (ha : 0<a)
    (h : b^100 ≤ 2^price b a * a^100) :
    log b - log a ≤ (price b a:ℝ) * (log 2/100) := by
  have he := log_le_log (by positivity : (0:ℝ)<(b:ℝ)^100)
    (show (b:ℝ)^100 ≤ 2^price b a*(a:ℝ)^100 by exact_mod_cast h)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at he
  push_cast at he
  linarith

theorem numerical {H x C S B Q : ℝ} (hH : log 10500 ≤ H) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hc : 0 ≤ C) (hs : C ≤ S)
    (h0 : 1335*C+B+Q ≤ 1335*S+129*C) (h1 : 1350*C+Q ≤ 1335*S) :
    C*(H-0.90+x) ≤ S*H-(1-x)*(B*(log 2/100))-Q*(log 2/100) := by
  have hL := log_le_log (by norm_num : (0:ℝ) < 2^1335)
    (show (2:ℝ)^1335 ≤ 10500^100 by exact_mod_cast (show (2:ℕ)^1335 ≤ 10500^100 by decide +kernel))
  rw [log_pow,log_pow] at hL
  push_cast at hL
  have hl : 1335*(log 2/100) ≤ H := by linarith
  have h2 : 0 ≤ log 2 / 100 := by linarith [log_two_gt_d9]
  have l0 : C*(H-0.90) ≤ S*H-B*(log 2/100)-Q*(log 2/100) := by
    linarith only [mul_le_mul_of_nonneg_right h0 h2,
      mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hl),
      mul_le_mul_of_nonneg_right (show 129*(log 2/100) ≤ 0.90 by linarith [log_two_lt_d9]) hc]
  have l1 : C*(H+0.1) ≤ S*H-Q*(log 2/100) := by
    linarith only [mul_le_mul_of_nonneg_right h1 h2,
      mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hl),
      mul_le_mul_of_nonneg_right (show 0.1 ≤ 15*(log 2/100) by linarith [log_two_gt_d9]) hc]
  linarith only [mul_le_mul_of_nonneg_left l0 (sub_nonneg.mpr hx'),mul_le_mul_of_nonneg_left l1 hx]
end JSP546.Sharp
