import JSP546.Gain
import JSP546.LargeScalar
import JSP546.Transfer

/-! A tangent bound for the fee and the high-height exclusion for moderate lengths. -/
namespace JSP546
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open Real Finset

private theorem tangent_fee {n : ℕ} (hn : 0 < n) (i : ℕ) :
    1.5*u n i-0.048 ≤ log (√(n:ℝ)) - log (apNorm ((n:ℝ)/2) i)/2 := by
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hpos : 0 < apNorm ((n:ℝ)/2) i := by unfold apNorm; positivity
  have h := Real.log_le_sub_one_of_pos
    (mul_pos (by norm_num : (0:ℝ)<3/2) (div_pos hpos hn0))
  rw [log_mul (by norm_num) (by positivity), log_div (by norm_num) (by norm_num),
    log_div hpos.ne' hn0.ne'] at h
  have hu : apNorm ((n:ℝ)/2) i/n = 1-2*u n i := by
    unfold apNorm u
    field_simp
    ring
  rw [hu] at h
  rw [Real.log_sqrt hn0.le]
  linarith [Real.log_three_gt_d9,Real.log_two_lt_d9]

private theorem tangent_gain {a d n p : ℕ} {B : Band} (hn : 0 < n) (hlo : B.lo = 1)
    (hhi : B.hi = 4*√(n:ℝ)) (hp : p ∈ active a d n) :
    score (peak a d n p) * log p + 0.6495*(u n (idx a d n p) * load a d n p) -
      0.020784*load a d n p ≤ gain a d n B p * √(n:ℝ) := by
  have hpr := (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1
  have hm := (mem_filter.mp hp).2
  let F := apChoice a d (idx a d n) (primeWeight a d n)
    (primeWeight_nonneg a d n) ⟨p,hpr⟩
  have hF : F = apFlag (idx a d n p) (peak a d n p) p (primeWeight a d n p)
      (primeWeight_nonneg a d n p) hpr := by
    simp only [F, apChoice, ← idx_peak, hm, ite_true]
  have hw : F.w = primeWeight a d n p := by rw [hF]; rfl
  have h1 : score (peak a d n p) * log p/√(n:ℝ) ≤ F.psi B - F.w * log (√(n:ℝ)) :=
    psi_lower (m := (peak a d n p:ℝ)) hlo hhi (by exact_mod_cast hm)
      (Real.log_pos (by exact_mod_cast hpr.one_lt)) (Real.one_le_sqrt.mpr (by exact_mod_cast hn))
      hw (by rw [hF]; rfl) (by rw [hF]; rfl)
  have h2 := mul_le_mul_of_nonneg_right (primeWeight_lower hp)
    ((u_nonneg hn (idx_le a d n p)).trans (u_fee hn (idx a d n p)))
  have h3 := mul_le_mul_of_nonneg_left (tangent_fee hn (idx a d n p))
    (div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.433) (load_nonneg a d n p)) (sqrt_nonneg (n:ℝ)))
  rw [← hw] at h2
  rw [← div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn : (0:ℝ)<n)),gain,dite_eq_left hpr]
  change _ ≤ F.psi B - F.w * (log (apNorm ((n:ℝ)/2) (idx a d n p)) / 2)
  simp only [div_eq_mul_inv] at h1 h2 h3 ⊢
  linarith only [h1,h2,h3]

private theorem large_weight {a d n y l : ℕ}
    (ha : 0 < a) (hc : a.Coprime d)
    (eq : block a d n = y^l) (hl : 2 ≤ l)
    (hr : LargeRange n (log (a+n*d : ℕ))) :
    2*(1-1/(4*√(n:ℝ)))+2*(log (a+n*d : ℕ)/(2*√(n:ℝ))) <
      ∑ p ∈ active a d n, primeWeight a d n p := by
  obtain ⟨hn,hn',hH,h⟩ := large_basic hr
  have hs : 0 < √(n:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have h10 : √(n:ℝ) ≤ 10 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by exact_mod_cast (show n ≤ 10^2 from hr.2.1.trans (by decide))⟩
  have hw := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.trans (active_mass ha hc hn eq hl))
      (by norm_num : (0:ℝ) ≤ 0.433)) hs.le).trans (weight_lower a d n)
  apply lt_of_lt_of_le _ hw
  field_simp
  nlinarith only [h10,hH,mul_le_mul_of_nonneg_right hn' (show 0 ≤ log (a+n*d : ℕ) by linarith)]

private theorem large_gain_total {a d n y l : ℕ} {B : Band}
    (ha : 0 < a) (hc : a.Coprime d) (eq : block a d n = y^l) (hl : 2 ≤ l)
    (hr : LargeRange n (log (a+n*d : ℕ)))
    (hlo : B.lo = 1) (hhi : B.hi = 4*√(n:ℝ)) :
    2*(1-1/(4*√(n:ℝ)))*log (a+n*d : ℕ) ≤ ∑ p ∈ active a d n, gain a d n B p := by
  have hn : 0<n := (large_basic hr).1
  have hs : 0 < √(n:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hm := active_mass ha hc hn eq hl
  have hsc := active_score (c:=0.366) ha hc hn eq (Or.inr ⟨rfl,hl⟩)
  have hfee := savings (d:=d) ha hn
  have hg := sum_le_sum (s := active a d n) (fun _ hp => tangent_gain hn hlo hhi hp)
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← Finset.sum_mul] at hg
  apply (mul_le_mul_iff_left₀ hs).mp
  have hid : 2*(1-1/(4*√(n:ℝ)))*log (a+n*d : ℕ)*√(n:ℝ) =
      (2*√(n:ℝ)-0.5)*log (a+n*d : ℕ) := by field_simp; ring
  rw [hid]
  apply (large_scalar hr).trans
  linarith only [hm,hsc,hfee,hg]

theorem large_exclusion {a d n y l : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d)
    (hl : 2 ≤ l) (hr : LargeRange n (log (a+n*d : ℕ))) : block a d n ≠ y^l := by
  intro eq
  have hn := (large_basic hr).1
  have hs : 1 ≤ √(n:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  let B : Band := ⟨1,4*√(n:ℝ),zero_lt_one,by linarith⟩
  have hw : B.width = 1-1/(4*√(n:ℝ)) := by simp [B,Band.width]
  have hW := large_weight ha hc eq hl hr
  rw [← hw] at hW
  have upper := (active_spectral_limit ha hd hc hn B hW (gain a d n B)
    (fun p _ => gain_eq a d n B p)).trans_lt (LargeArch.arch_upper ha hd hr.1 rfl rfl)
  exact (not_le.mpr upper) (large_gain_total ha hc eq hl hr rfl rfl)

#print axioms large_exclusion
end JSP546
