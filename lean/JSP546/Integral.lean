import OAI.NumberTheory.Beal.Cyclic.Gain
import OAI.NumberTheory.Beal.Profile.LogHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A local gain bound on [1,4s). Dilation transfers the integral to
OpenAI's cyclic gain theorem on [1/(4s),1). Only the gain field of
the resulting Credible structure is used.
-/
namespace JSP546
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open Real MeasureTheory Set

noncomputable section

private def shrinkFlag (F : Flag) (q : ℝ) (hq : 0 < q) : Flag where
  mat := F.mat
  det := F.det
  w := F.w
  c := F.c / q
  d := F.d / q
  w_nonneg := F.w_nonneg
  c_nonneg := div_nonneg F.c_nonneg hq.le
  d_le := div_le_div_of_nonneg_right F.d_le hq.le

private theorem psi_dilate (F : Flag) {B : Band} {q : ℝ} (hlo : B.lo = 1)
    (hhi : B.hi = q) (hq : 1 < q) :
    F.psi B = (shrinkFlag F q (zero_lt_one.trans hq)).psi (Cyclic.freq q hq) := by
  have hq' : 0 < q := zero_lt_one.trans hq
  have hpre : (fun r : ℝ => q*r) ⁻¹' (B : Set ℝ) = (Cyclic.freq q hq : Set ℝ) := by
    ext x
    change (B.lo ≤ q*x ∧ q*x < B.hi) ↔ q⁻¹ ≤ x ∧ x < 1
    rw [hlo, hhi, ← div_le_iff₀' hq', ← lt_div_iff₀' hq', div_self hq'.ne', one_div]
  unfold Flag.psi
  change (∫ v in (B : Set ℝ), min F.w (min (2*F.c/v - F.w) (F.d/v)) ∂Profile.logHaar) = _
  rw [← (Profile.logHaar_mul hq').setIntegral_preimage_emb (Profile.mul_me hq'), hpre]
  apply setIntegral_congr_fun (by rw [Band.coe_eq]; exact measurableSet_Ico)
  intro x hx
  dsimp [shrinkFlag]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring_nf

private theorem chosen_weight {m u s : ℝ} (hm : 2 ≤ m) (hu : 0 < u) (hs : 0 < s) :
    Cyclic.chosenW (4*s) (log s) (m*u/(4*s)) ((m-1)*u/(4*s)) =
    √(m^2-1)*u/(2*s) := by
  have h0 : 0 ≤ m^2-1 := by nlinarith
  have h1 : exp (-log s/2) * √(4*s) = 2 := by
    rw [neg_div, ← Real.log_sqrt hs.le, exp_neg, exp_log (Real.sqrt_pos.mpr hs),
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
      show √(4:ℝ) = 2 from (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)]
    have h2 := Real.sqrt_pos.mpr hs
    field_simp
  have h2 : (m-1)*u/(4*s) * (2*(m*u/(4*s)) - (m-1)*u/(4*s)) =
      (√(m^2-1)*u/(4*s))^2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt h0]
    ring
  rw [Cyclic.chosenW, h1, h2, Real.sqrt_sq (by positivity)]
  ring

/-- Gain from a prime of maximal order m and logarithm u. -/
theorem psi_lower {F : Flag} {B : Band} {m u s : ℝ}
    (hlo : B.lo = 1) (hhi : B.hi = 4*s) (hm : 2 ≤ m) (hu : 0 < u) (hs : 1 ≤ s)
    (hw : F.w = √(m^2-1)*u/(2*s)) (hc : F.c = m*u) (hd : F.d = (m-1)*u) :
    (√(m^2-1)-m/2)*u/s ≤ F.psi B - F.w * log s := by
  have hs' : 0 < s := zero_lt_one.trans_le hs
  have hq : 1 < 4*s := by linarith
  let G := shrinkFlag F (4*s) (zero_lt_one.trans hq)
  have gw : G.w = Cyclic.chosenW (4*s) (log s) G.c G.d := by
    change F.w = Cyclic.chosenW (4*s) (log s) (F.c/(4*s)) (F.d/(4*s))
    rw [hw, hc, hd, chosen_weight hm hu hs']
  have gd : 0 ≤ G.d := by
    change 0 ≤ F.d/(4*s)
    rw [hd]
    exact div_nonneg (mul_nonneg (by linarith) hu.le) (by positivity)
  have gain := (Cyclic.Credible.chosen hq (Real.log_nonneg hs) gw gd le_rfl).gain
  change (4*s-1) * (2 * (Cyclic.chosenW (4*s) (log s) G.c G.d - G.c) / (4*s-1)) ≤
    G.psi (Cyclic.freq (4*s) hq) - G.w * log s at gain
  rw [← gw, mul_div_cancel₀ _ (sub_pos.mpr hq).ne'] at gain
  rw [psi_dilate F hlo hhi hq]
  refine le_trans (le_of_eq ?_) gain
  change (√(m^2-1)-m/2)*u/s = 2*(F.w - F.c/(4*s))
  rw [hw, hc]
  ring

#print axioms psi_lower
end
end JSP546
