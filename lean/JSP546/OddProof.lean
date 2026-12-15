import JSP546.SharpProof
import JSP546.OddPrice
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Uniform Archimedean estimate for the rational spectral test. -/
namespace JSP546.OddSharp
open JSP546.Sharp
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

private theorem entropy_bound {q : ℝ} (hq : 9 ≤ q) :
    q/(q-1) * log q - log (q-1) < 0.4 := by
  have hq0 : 0 < q := by linarith
  have hd : 0 < q-1 := by linarith
  have hlog : log 9 < 2.199 := by
    rw [show (9:ℝ) = 3^2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
  have h₁ := Real.log_le_sub_one_of_pos (show 0 < q/9 by positivity)
  rw [Real.log_div hq0.ne' (by norm_num)] at h₁
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hq0 hd)
  rw [Real.log_div hq0.ne' hd.ne'] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ hd.le
  have h₄ : (q-1)*(q/(q-1)-1) = 1 := by field_simp; ring
  rw [h₄] at h₃
  rw [sub_lt_iff_lt_add, div_mul_eq_mul_div, div_lt_iff₀ hd]
  linarith only [hq,hlog,h₁,h₃,Real.log_three_lt_d9]

theorem arch_theta {B : Band} (hlo : B.lo = 1) (hhi : 9 ≤ B.hi) :
    2*theta B < -2.004 := by
  unfold theta
  simp only [hlo, div_one]
  rw [Real.log_mul (show 2 * π ≠ 0 by positivity) (Real.exp_pos 1).ne', log_exp]
  linarith only [entropy_bound hhi, euler_bound, log_pi_bound]

theorem arch_upper_real {a d n : ℝ} {B : Band} (ha : 0 < a) (hd : 0 < d) (hn : 9 ≤ n)
    (hlo : B.lo = 1) (hhi : B.hi = 3*√n) :
    B.width * (log (Sharp.apEnergy a d (n/4)) + 2*B.len + 4*theta B) <
      2*(1-1/(3*√n)) * (log (a+n*d) - 0.77 + a/(a+n*d)) := by
  have hn0 : 0 < n := by linarith
  have ht : 9 ≤ B.hi := by
    rw [hhi]
    linarith [Real.le_sqrt_of_sq_le (show (9/3:ℝ)^2 ≤ n by linarith)]
  have hlen : B.len = log 3 + log n/2 := by
    rw [Band.len, hlo, div_one, hhi, Real.log_mul (by norm_num) (by positivity),
      Real.log_sqrt hn0.le]
  have hwidth : B.width = 1-1/(3*√n) := by rw [Band.width, hlo, hhi, div_one]
  rw [← hwidth, mul_assoc, mul_left_comm]
  apply mul_lt_mul_of_pos_left _ B.width_pos
  linarith only [arch_theta hlo ht, Sharp.energy_log_le ha hd hn0, hlen, Real.log_three_lt_d9]

theorem arch_upper {a d n : ℕ} {B : Band} (ha : 0 < a) (hd : 0 < d) (hn : 9 ≤ n)
    (hlo : B.lo = 1) (hhi : B.hi = 3*√(n:ℝ)) :
    B.width * (log (Sharp.apEnergy a d ((n:ℝ)/4)) + 2*B.len + 4*theta B) <
      2*(1-1/(3*√(n:ℝ))) * (log (a+n*d : ℕ) - 0.77 + (a:ℝ)/(a+n*d:ℕ)) := by
  push_cast
  exact arch_upper_real (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hd)
    (by exact_mod_cast hn) hlo hhi


noncomputable section

theorem fee_nonneg {n : ℕ} (hn : 9 ≤ n) (i : ℕ) : 0 ≤ fee n i := by
  have hn' : (9:ℝ) ≤ n := by exact_mod_cast hn
  apply div_nonneg (Real.log_nonneg _) (by norm_num)
  unfold Sharp.apNorm
  exact le_add_of_le_of_nonneg (by linarith) (by positivity)


theorem price_le {n i W : ℕ} (hn : 0<n)
    (hW : 27^2*(3*W+2000)^4*(n^2+4*(2*i-n+(n-2*i))^2) ≤ 4*n^2*3000^4*32^2) :
    (W:ℝ)/1000 + 2/3 ≤ (2*√8/3) * coeff (√(n:ℝ)) (fee n i) := by
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hv : 0 < Sharp.apNorm ((n:ℝ)/4) i := by unfold Sharp.apNorm; positivity
  have hnorm : (n:ℝ)^2+4*((2*i-n+(n-2*i):ℕ):ℝ)^2 = 4*n*Sharp.apNorm ((n:ℝ)/4) i := by
    unfold Sharp.apNorm
    rcases le_total (2*i) n with hi|hi
    · rw [Nat.sub_eq_zero_of_le hi,zero_add,Nat.cast_sub hi]
      push_cast; field_simp; ring
    · rw [Nat.sub_eq_zero_of_le hi,add_zero,Nat.cast_sub hi]
      push_cast; field_simp; ring
  have h : 27^2*(3*(W:ℝ)+2000)^4*((n:ℝ)^2+4*((2*i-n+(n-2*i):ℕ):ℝ)^2) ≤
      4*(n:ℝ)^2*3000^4*32^2 := by exact_mod_cast hW
  rw [hnorm] at h
  by_contra! hc
  have h4 := pow_lt_pow_left₀ hc (mul_nonneg (by positivity) (coeff_nonneg _ _)) (show 4≠0 by decide)
  have h3 : (2*√(8:ℝ)/3)^4=1024/81 := by
    rw [div_pow,mul_pow,show (4:ℕ) = 2*2 by decide,pow_mul (√(8:ℝ)),Real.sq_sqrt (by norm_num)]
    norm_num
  rw [mul_pow,h3] at h4
  have ht := mul_lt_mul_of_pos_right h4 hv
  linarith only [h,mul_lt_mul_of_pos_right ht hn0,congrArg (fun x : ℝ => x*n) (Sharp.coeff_eq hn i)]


theorem coeff_lower {n i : ℕ} (hn : 0<n) (hi : i≤n) :
    1/2 ≤ coeff (√(n:ℝ)) (fee n i) := by
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hi' : (i:ℝ) ≤ n := Nat.cast_le.mpr hi
  have hv : 0 < Sharp.apNorm ((n:ℝ)/4) i := by unfold Sharp.apNorm; positivity
  have hu : Sharp.apNorm ((n:ℝ)/4) i ≤ (5:ℝ)/4*n := by
    unfold Sharp.apNorm
    field_simp
    nlinarith only [mul_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i) (sub_nonneg.mpr hi')]
  by_contra! hc
  have h4 := pow_lt_pow_left₀ hc (coeff_nonneg _ _) (show 4≠0 by decide)
  linarith only [Sharp.coeff_eq hn i,hu,hn0,mul_lt_mul_of_pos_right h4 hv]

private theorem local_bound {m : ℕ} (hm : 2≤m) {t z : ℝ} (ht : 1/2≤t) (hu : t≤1)
    (hz : z+2/3 ≤ (2*√8/3)*t) :
    z * (if m=2 then (1:ℝ) else m) + 2/3*m ≤ 2*t*√((m:ℝ)^2-1) ∧ z≤2 := by
  have ht' : 0 ≤ t := by linarith
  have h8 : √(8:ℝ) ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hz' : z+2/3 ≤ 2*t := by linarith only [hz,mul_le_mul_of_nonneg_right h8 ht']
  refine ⟨?_,by linarith only [hz',hu]⟩
  by_cases h : m=2
  · rw [ite_eq_left h,h]
    norm_num only [Nat.cast_ofNat]
    have hh : (5:ℝ)/3 ≤ √((2:ℝ)^2-1) := Real.le_sqrt_of_sq_le (by norm_num)
    linarith only [hz',ht,mul_le_mul_of_nonneg_left hh ht']
  · rw [ite_eq_right h]
    have h3 : (3:ℝ)≤m := by exact_mod_cast (show 3≤m by omega)
    have hh : √8*(m:ℝ)/3 ≤ √((m:ℝ)^2-1) := by
      apply Real.le_sqrt_of_sq_le
      rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num)]
      nlinarith
    linarith only [mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg m),
      mul_le_mul_of_nonneg_left hh ht']

open Finset
variable {a d n p N : ℕ} {H₀ : ℝ}
theorem newWeight_lower (hn : 0<n) (W D : ℕ → ℕ) (hcert : Cert n N W D H₀)
    (hp : p ∈ active a d n) :
    (W (idx a d n p) : ℝ)/1000 * load' a d n p + 2/3*load a d n p ≤
      2*√(n:ℝ)*newWeight a d n p ∧
    4/3*((W (idx a d n p) : ℝ)/1000 * load' a d n p) ≤
      2*√(n:ℝ)*newWeight a d n p := by
  have hs : 0 < √(n:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hm := (mem_filter.mp hp).2
  have hi := idx_le a d n p
  have h₁ := local_bound hm (coeff_lower hn hi) (coeff_upper hn _) (price_le hn (hcert.1 _ hi))
  have h : (W (idx a d n p) : ℝ)/1000 * load' a d n p + 2/3*load a d n p ≤
      2*√(n:ℝ)*newWeight a d n p := by
    unfold load' load newWeight
    rw [← mul_div_assoc,le_div_iff₀ hs]
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁.1
      (log_nat_nonneg p)) hs.le]
  refine ⟨h,le_trans ?_ h⟩
  have hL : 0 ≤ load' a d n p := by
    unfold load'; exact mul_nonneg (by split <;> positivity) (log_nat_nonneg p)
  have hle : load' a d n p ≤ load a d n p := by
    unfold load' load
    apply mul_le_mul_of_nonneg_right _ (log_nat_nonneg p)
    split
    · exact_mod_cast (show 1≤peak a d n p by omega)
    · exact le_rfl
  linarith only [hle,mul_le_mul_of_nonneg_right h₁.2 hL]
theorem newGain_lower {B : Band} {N : ℕ}
    (hn : 9≤n) (W D : ℕ → ℕ) (hcert : Cert n N W D H₀)
    (hlo : B.lo = 1) (hhi : B.hi = 3*√(n:ℝ)) (hp : p ∈ active a d n) :
    (W (idx a d n p) : ℝ)/1000 * load' a d n p ≤ √(n:ℝ)*newGain a d n B p := by
  have hn' : 0<n := by omega
  have hs : 1 ≤ √(n:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn')
  have hs0 : 0 < √(n:ℝ) := by linarith
  have hpr := (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1
  have hm := (mem_filter.mp hp).2
  let F := apChoice a d (idx a d n) (newWeight a d n)
    (newWeight_nonneg a d n) ⟨p,hpr⟩
  have hF : F = apFlag (idx a d n p) (peak a d n p) p (newWeight a d n p)
      (newWeight_nonneg a d n p) hpr := by
    simp only [F, apChoice, ← idx_peak, hm, ite_true]
  have hw : F.w = newWeight a d n p := by rw [hF]; rfl
  have hg := Sharp.psi_lower (F := F) (m := (peak a d n p:ℝ)) hlo hhi (by exact_mod_cast hm)
    (Real.log_pos (by exact_mod_cast hpr.one_lt : (1:ℝ)<p)) hs (fee_nonneg hn (idx a d n p))
    hw (by rw [hF]; rfl) (by rw [hF]; rfl)
  rw [newGain,dite_eq_left hpr]
  change _ ≤ √(n:ℝ)*(F.psi B-F.w*fee n (idx a d n p))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg hs0.le)
  rw [hw]
  have hh := newWeight_lower hn' W D hcert hp
  have he : √(n:ℝ)*(2*(newWeight a d n p-(peak a d n p:ℝ)*log p/(3*√(n:ℝ)))) =
      2*√(n:ℝ)*newWeight a d n p - 2/3*load a d n p := by
    unfold load
    field_simp
  rw [he]
  linarith only [hh.1]

private theorem stable_aux {s H x A : ℝ} (hs : 3 ≤ s) (hH : 8 ≤ H) (hx : 0 ≤ x)
    (h : 4/3*((2*s-2/3)*(H-0.77+x)) ≤ 2*s*A) :
    2*(1-1/(3*s)) + 2*(H/s) < A := by
  have hs' : 0 < s := by linarith
  have hx' := mul_nonneg (show 0 ≤ 2*s-2/3 by linarith) hx
  have hsh := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hH)
  have h₁ : 2*(1-1/(3*s)) + 2*(H/s) < 2+2*(H/s) := by
    linarith only [show 0 < 1/(3*s) by positivity]
  apply h₁.trans
  apply (mul_lt_mul_iff_right₀ hs').mp
  rw [mul_add, ← mul_assoc, mul_comm s (2:ℝ), mul_assoc, mul_div_cancel₀ _ hs'.ne']
  linarith only [h,hx',hsh,hs,hH]

theorem exclude {a d n N : ℕ} {H₀ : ℝ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d)
    (hn : 9≤n) (hN : n≤N) (h8 : 8 ≤ H₀) (hH : H₀ ≤ log (a+n*d:ℕ))
    (hp : ∀ p∈(block a d n).primeFactors, N<p → 3≤peak a d n p)
    (W D : ℕ → ℕ) (hcert : Cert n N W D H₀) : False := by
  have hn' : 0<n := by omega
  have hs : 3 ≤ √(n:ℝ) := Real.le_sqrt_of_sq_le (by
    norm_num; exact_mod_cast (show 9≤n by omega))
  have hs' : 0 < √(n:ℝ) := by linarith
  let B : Band := ⟨1,3*√(n:ℝ),zero_lt_one,by linarith⟩
  have hl := price_lower ha hc hn hN hH hp W D hcert
  have hW : 2*B.width + 2*(log (a+n*d:ℕ)/√(n:ℝ)) <
      ∑ p ∈ active a d n, newWeight a d n p := by
    rw [show B.width = 1-1/(3*√(n:ℝ)) by simp [B,Band.width]]
    apply stable_aux hs (h8.trans hH) (show 0 ≤ (a:ℝ)/(a+n*d:ℕ) by positivity)
    have hm := mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ 4/3 by norm_num)
    rw [mul_sum] at hm ⊢
    exact hm.trans (sum_le_sum fun _ hp' => (newWeight_lower hn' W D hcert hp').2)
  have hupper := (Sharp.active_spectral_limit ha hd hc hn' B hW (newGain a d n B)
    (fun p _ => by rw [newGain, dite_eq_left p.property]; rfl)).trans_lt (arch_upper ha hd hn rfl rfl)
  have hlow := hl.trans (sum_le_sum fun p hp' => newGain_lower (B:=B) hn W D hcert rfl rfl hp')
  rw [← mul_sum] at hlow
  have he : 2*√(n:ℝ)-2/3 = √(n:ℝ)*(2*(1-1/(3*√(n:ℝ)))) := by field_simp
  rw [he,mul_assoc] at hlow
  exact (not_le.mpr hupper) ((mul_le_mul_iff_right₀ hs').mp hlow)

#print axioms exclude
end
end JSP546.OddSharp
