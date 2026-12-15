import JSP546.SharpScalar
import JSP546.OddDef
namespace JSP546.OddSharp
open Real Finset JSP546.Sharp

def Table (n N C j : ℕ) (W D : ℕ → ℕ) : Prop :=
  let S := total (fun i => W (i+1)) n
  let B := total (fun i => W (i+1)*price n (i+1)) n
  let Q := total (fun p => if Nat.Prime p then D p * price p 1 else 0) (N+1)
  (6000^2*n ≤ (3*C+2000)^2) ∧ C ≤ S ∧
  (100*j)*C+B+Q ≤ (100*j)*S+111*C ∧ (100*j+34)*C+Q ≤ (100*j)*S ∧
  ((List.range n).all fun i => decide (n^100 ≤ 2^price n (i+1)*(i+1)^100)) = true ∧
  ((List.range (N+1)).all fun p => decide (p^100 ≤ 2^price p 1 * 1^100)) = true

instance (n N C j : ℕ) (W D : ℕ → ℕ) : Decidable (Table n N C j W D) := by
  unfold Table
  dsimp only
  infer_instance

theorem numerical {j : ℕ} {H x C S B Q : ℝ} (hH : (j:ℝ)*log 2 ≤ H) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hc : 0 ≤ C) (hs : C ≤ S)
    (h0 : (100*j)*C+B+Q ≤ (100*j)*S+111*C) (h1 : (100*j+34)*C+Q ≤ (100*j)*S) :
    C*(H-0.77+x) ≤ S*H-(1-x)*(B*(log 2/100))-Q*(log 2/100) := by
  have hl : (100*(j:ℝ))*(log 2/100) ≤ H := by linarith
  have h2 : 0 ≤ log 2 / 100 := by linarith [log_two_gt_d9]
  have l0 : C*(H-0.77) ≤ S*H-B*(log 2/100)-Q*(log 2/100) := by
    linarith only [mul_le_mul_of_nonneg_right h0 h2,
      mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hl),
      mul_le_mul_of_nonneg_right (show 111*(log 2/100) ≤ 0.77 by linarith [log_two_lt_d9]) hc]
  have l1 : C*(H+0.23) ≤ S*H-Q*(log 2/100) := by
    linarith only [mul_le_mul_of_nonneg_right h1 h2,
      mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hl),
      mul_le_mul_of_nonneg_right (show 0.23 ≤ 34*(log 2/100) by linarith [log_two_gt_d9]) hc]
  linarith only [mul_le_mul_of_nonneg_left l0 (sub_nonneg.mpr hx'),mul_le_mul_of_nonneg_left l1 hx]
end JSP546.OddSharp
