import JSP546.SharpPrice
import JSP546.SharpXi
import JSP546.SharpDef
import OAI.NumberTheory.Beal.Cyclic.Gain
import OAI.NumberTheory.Beal.Profile.LogHaar
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Uniform Archimedean estimate for the rational spectral test. -/
namespace JSP546.Sharp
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
    q/(q-1) * log q - log (q-1) < 0.25 := by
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
    2*theta B < -2.15 := by
  unfold theta
  simp only [hlo, div_one]
  rw [Real.log_mul (show 2 * π ≠ 0 by positivity) (Real.exp_pos 1).ne', log_exp]
  linarith only [entropy_bound hhi, euler_bound, log_pi_bound]

theorem energy_pos {a d n : ℝ} (ha : 0 < a) (hd : 0 < d) (hn : 0 < n) :
    0 < apEnergy a d (n/4) := by
  unfold apEnergy
  positivity

theorem energy_log_le {a d n : ℝ} (ha : 0 < a) (hd : 0 < d) (hn : 0 < n) :
    log (apEnergy a d (n/4)) ≤ 2*log (a+n*d) - log n + 0.25 + 2*(a/(a+n*d)) := by
  have h : apEnergy a d (n/4) ≤ (a+n*d+a)^2 * (5/4) / n := by
    unfold apEnergy
    field_simp
    nlinarith only [mul_pos ha (mul_pos hn hd),sq_nonneg a]
  have h₁ := Real.log_le_sub_one_of_pos (show (0:ℝ)<5/4 by norm_num)
  have h₂ := Real.log_le_sub_one_of_pos (show 0<(a+n*d+a)/(a+n*d) by positivity)
  rw [Real.log_div (by positivity) (by positivity), add_div, div_self (by positivity)] at h₂
  refine (Real.log_le_log (energy_pos ha hd hn) h).trans ?_
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by norm_num),
    Real.log_pow]
  norm_num
  linarith only [h₁,h₂]

theorem arch_upper_real {a d n : ℝ} {B : Band} (ha : 0 < a) (hd : 0 < d) (hn : 34 ≤ n)
    (hlo : B.lo = 1) (hhi : B.hi = 3*√n) :
    B.width * (log (apEnergy a d (n/4)) + 2*B.len + 4*theta B) <
      2*(1-1/(3*√n)) * (log (a+n*d) - 0.9 + a/(a+n*d)) := by
  have hn0 : 0 < n := by linarith
  have ht : 17 ≤ B.hi := by
    rw [hhi]
    linarith [Real.le_sqrt_of_sq_le (show (17/3:ℝ)^2 ≤ n by linarith)]
  have hlen : B.len = log 3 + log n/2 := by
    rw [Band.len, hlo, div_one, hhi, Real.log_mul (by norm_num) (by positivity),
      Real.log_sqrt hn0.le]
  have hwidth : B.width = 1-1/(3*√n) := by rw [Band.width, hlo, hhi, div_one]
  rw [← hwidth, mul_assoc, mul_left_comm]
  apply mul_lt_mul_of_pos_left _ B.width_pos
  linarith only [arch_theta hlo ht, energy_log_le ha hd hn0, hlen, Real.log_three_lt_d9]

theorem arch_upper {a d n : ℕ} {B : Band} (ha : 0 < a) (hd : 0 < d) (hn : 34 ≤ n)
    (hlo : B.lo = 1) (hhi : B.hi = 3*√(n:ℝ)) :
    B.width * (log (apEnergy a d ((n:ℝ)/4)) + 2*B.len + 4*theta B) <
      2*(1-1/(3*√(n:ℝ))) * (log (a+n*d : ℕ) - 0.9 + (a:ℝ)/(a+n*d:ℕ)) := by
  push_cast
  exact arch_upper_real (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hd)
    (by exact_mod_cast hn) hlo hhi

#print axioms arch_upper
end JSP546.Sharp

/-!
A local gain bound on [1,3s). Dilation transfers the integral to
OpenAI's cyclic gain theorem on [1/(3s),1). Only the gain field of
the resulting Credible structure is used.
-/
namespace JSP546.Sharp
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


def coeff (s σ : ℝ) : ℝ := exp (-σ/2)*√(3*s)/3

theorem coeff_nonneg (s σ : ℝ) : 0 ≤ coeff s σ := by
  unfold coeff
  positivity

private theorem chosen_weight {m u s : ℝ} (σ : ℝ) (hm : 2 ≤ m) (hu : 0 < u) (hs : 0 < s) :
    Cyclic.chosenW (3*s) σ (m*u/(3*s)) ((m-1)*u/(3*s)) =
    coeff s σ * √(m^2-1)*u/s := by
  have h0 : 0 ≤ m^2-1 := by nlinarith
  have h2 : (m-1)*u/(3*s) * (2*(m*u/(3*s)) - (m-1)*u/(3*s)) =
      (√(m^2-1)*u/(3*s))^2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt h0]
    ring
  rw [Cyclic.chosenW, h2, Real.sqrt_sq (by positivity)]
  unfold coeff
  ring

theorem psi_lower {F : Flag} {B : Band} {m u s σ : ℝ}
    (hlo : B.lo = 1) (hhi : B.hi = 3*s) (hm : 2 ≤ m) (hu : 0 < u) (hs : 1 ≤ s)
    (hσ : 0 ≤ σ) (hw : F.w = coeff s σ * √(m^2-1)*u/s) (hc : F.c = m*u)
    (hd : F.d = (m-1)*u) :
    2*(F.w-m*u/(3*s)) ≤ F.psi B - F.w * σ := by
  have hs' : 0 < s := zero_lt_one.trans_le hs
  have hq : 1 < 3*s := by linarith
  let G := shrinkFlag F (3*s) (zero_lt_one.trans hq)
  have gw : G.w = Cyclic.chosenW (3*s) σ G.c G.d := by
    change F.w = Cyclic.chosenW (3*s) σ (F.c/(3*s)) (F.d/(3*s))
    rw [hw, hc, hd, chosen_weight σ hm hu hs']
  have gd : 0 ≤ G.d := by
    change 0 ≤ F.d/(3*s)
    rw [hd]
    exact div_nonneg (mul_nonneg (by linarith) hu.le) (by positivity)
  have gain := (Cyclic.Credible.chosen hq hσ gw gd le_rfl).gain
  change (3*s-1) * (2 * (Cyclic.chosenW (3*s) σ G.c G.d - G.c) / (3*s-1)) ≤
    G.psi (Cyclic.freq (3*s) hq) - G.w * σ at gain
  rw [← gw, mul_div_cancel₀ _ (sub_pos.mpr hq).ne'] at gain
  rw [psi_dilate F hlo hhi hq,← hc]
  exact gain

def fee (n i : ℕ) : ℝ := log (apNorm ((n:ℝ)/4) i)/2

theorem fee_nonneg {n : ℕ} (hn : 34 ≤ n) (i : ℕ) : 0 ≤ fee n i := by
  have hn' : (34:ℝ) ≤ n := by exact_mod_cast hn
  apply div_nonneg (Real.log_nonneg _) (by norm_num)
  unfold apNorm
  exact le_add_of_le_of_nonneg (by linarith) (by positivity)

lemma coeff_eq {n : ℕ} (hn : 0<n) (i : ℕ) :
    9*coeff (√(n:ℝ)) (fee n i)^4 * apNorm ((n:ℝ)/4) i = n := by
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hv : 0 < apNorm ((n:ℝ)/4) i := by unfold apNorm; positivity
  unfold coeff fee
  rw [div_pow,mul_pow,← Real.exp_nat_mul, show
    ((4:ℕ):ℝ)*(-(log (apNorm ((n:ℝ)/4) i)/2)/2) = -log (apNorm ((n:ℝ)/4) i)
    by push_cast; ring, Real.exp_neg,Real.exp_log hv,
    show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (by positivity), mul_pow,
    Real.sq_sqrt hn0.le]
  field_simp
  <;> ring

theorem coeff_upper {n : ℕ} (hn : 0<n) (i : ℕ) :
    coeff (√(n:ℝ)) (fee n i) ≤ 1 := by
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hv : (n:ℝ)/4 ≤ apNorm ((n:ℝ)/4) i := by
    unfold apNorm; exact le_add_of_nonneg_right (by positivity)
  by_contra! h
  have h4 := one_lt_pow₀ h (show 4≠0 by decide)
  nlinarith only [hn0,hv,coeff_eq hn i,mul_lt_mul_of_pos_right h4
    (show 0<apNorm ((n:ℝ)/4) i by linarith)]

theorem price_le {n i W : ℕ} (hn : 0<n)
    (hW : (3*W+2000)^4*(n^2+4*(2*i-n+(n-2*i))^2) ≤ 4*n^2*3000^4) :
    (W:ℝ)/1000 + 2/3 ≤ √3 * coeff (√(n:ℝ)) (fee n i) := by
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hv : 0 < apNorm ((n:ℝ)/4) i := by unfold apNorm; positivity
  have hnorm : (n:ℝ)^2+4*((2*i-n+(n-2*i):ℕ):ℝ)^2 = 4*n*apNorm ((n:ℝ)/4) i := by
    unfold apNorm
    rcases le_total (2*i) n with hi|hi
    · rw [Nat.sub_eq_zero_of_le hi,zero_add,Nat.cast_sub hi]
      push_cast; field_simp; ring
    · rw [Nat.sub_eq_zero_of_le hi,add_zero,Nat.cast_sub hi]
      push_cast; field_simp; ring
  have h : (3*(W:ℝ)+2000)^4*((n:ℝ)^2+4*((2*i-n+(n-2*i):ℕ):ℝ)^2) ≤
      4*(n:ℝ)^2*3000^4 := by exact_mod_cast hW
  rw [hnorm] at h
  by_contra! hc
  have h4 := pow_lt_pow_left₀ hc (mul_nonneg (sqrt_nonneg _) (coeff_nonneg _ _)) (show 4≠0 by decide)
  have h3 : (√(3:ℝ))^4=9 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (by norm_num)]
    norm_num
  rw [mul_pow,h3] at h4
  have ht := mul_lt_mul_of_pos_right h4 hv
  rw [coeff_eq hn i] at ht
  linarith only [h,mul_lt_mul_of_pos_right ht hn0]

#print axioms price_le
#print axioms psi_lower
end
end JSP546.Sharp
/-! Collect the finite places over the active rational primes. -/
noncomputable section
namespace JSP546.Sharp
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open OAI.NumberTheory.Transcendence.Arith NumberField Weighted

variable (K : Type) [Field K] [NumberField K] {a : ℕ} (d n : ℕ)


def newWeight (a d n p : ℕ) : ℝ :=
  coeff (Real.sqrt n) (fee n (idx a d n p)) *
    Real.sqrt ((peak a d n p : ℝ)^2-1) * Real.log p / Real.sqrt n

theorem newWeight_nonneg (a d n p : ℕ) : 0 ≤ newWeight a d n p :=
  div_nonneg (mul_nonneg (mul_nonneg (coeff_nonneg _ _) (Real.sqrt_nonneg _)) (log_nat_nonneg _))
    (Real.sqrt_nonneg _)

theorem newWeight_upper (a d n p : ℕ) (hn : 0<n) :
    newWeight a d n p ≤ load a d n p / Real.sqrt n := by
  unfold newWeight load
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (log_nat_nonneg p)
  refine (mul_le_of_le_one_left (Real.sqrt_nonneg _) (coeff_upper hn _)).trans ?_
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by linarith⟩

theorem newWeight_per_index {a : ℕ} (ha : 0 < a) (d n i : ℕ) (hn : 0<n) :
    ∑ p ∈ (active a d n).filter (fun p => idx a d n p = i), newWeight a d n p ≤
      Real.log (a+n*d : ℕ)/Real.sqrt n := by
  refine (Finset.sum_le_sum (fun p _ => newWeight_upper a d n p hn)).trans ?_
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  exact div_le_div_of_nonneg_right (load_per_index ha d n i) (Real.sqrt_nonneg _)

section
local notation "F" => apChoice a d (idx a d n) (newWeight a d n) (newWeight_nonneg a d n)

theorem active_finite (ha : 0 < a) :
    {v : FinPlace K | ¬(F v.resPrime).Null}.Finite := by
  have hs : {v : FinPlace K | v.resPrime.val ∈ active a d n}.Finite :=
    (active a d n).finite_toSet.preimage' fun p _ => FinPlace.finite_resPrime K p
  refine hs.subset ?_
  intro v hv
  apply (mem_active ha).mpr
  rw [idx_peak]
  by_contra h
  apply hv
  rw [apChoice,ite_eq_right h]
  exact apNull_null _ _

private theorem active_weight_eq (ha : 0 < a) (p : Nat.Primes) :
    (F p).w = if p.val ∈ active a d n then newWeight a d n p.val else 0 := by
  simp only [mem_active ha, idx_peak, apChoice]
  split <;> rfl

theorem active_stable (ha : 0 < a) (hn : 0<n) (B : Band)
    (hW : 2*B.width + 2*(Real.log (a+n*d : ℕ)/(Real.sqrt n)) <
      ∑ p ∈ active a d n, newWeight a d n p) :
    Stable B (fun v : FinPlace K => F v.resPrime) := by
  apply apChoice_stable B _ _ _ (Real.log (a+n*d : ℕ)/(Real.sqrt n))
    (active_finite K d n ha)
  · exact hW.trans_eq (wsum_active K (fun p => (F p).w) (newWeight a d n)
      (active_weight_eq d n ha)).symm
  · intro i
    have hw := newWeight_per_index ha d n i hn
    rw [Finset.sum_filter] at hw
    have he := wsum_active K (a := a) (d := d) (n := n)
      (fun p => if idx a d n p.val = i then (F p).w else 0)
      (fun p => if idx a d n p = i then newWeight a d n p else 0) (by
        intro p
        rw [active_weight_eq d n ha]
        split <;> simp)
    unfold wsum at he
    simpa only [mul_ite, mul_zero] using he.le.trans hw

variable {d n} in
theorem active_spectral_limit (ha : 0 < a) (hd : 0 < d) (hc : a.Coprime d) (hn : 0 < n)
    (B : Band) (hW : 2*B.width + 2*(Real.log (a+n*d : ℕ)/(Real.sqrt n)) <
      ∑ p ∈ active a d n, newWeight a d n p)
    (g : ℕ → ℝ) (hg : ∀ p : Nat.Primes, p.val ∈ active a d n →
      apTerm a d n B (idx a d n) (newWeight a d n) (newWeight_nonneg a d n) p = g p.val) :
    (∑ p ∈ active a d n, g p) ≤
      B.width * (Real.log (apEnergy a d ((n:ℝ)/4)) + 2*B.len + 4*theta B) := by
  let L := CyclotomicField 4 ℚ
  have : IsCyclotomicExtension {4} ℚ L := by
    convert! CyclotomicField.isCyclotomicExtension 4 ℚ using 1
  have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {4} ℚ L
  have : IsTotallyComplex L := IsCyclotomicExtension.Rat.isTotallyComplex L
    (show 2 < 4 by decide)
  have h := apInput_limit ha hd hc hn B _ _ _
    (active_stable L d n ha hn B hW) (active_finite L d n ha)
  refine (wsum_active L (apTerm a d n B (idx a d n) (newWeight a d n)
    (newWeight_nonneg a d n)) g ?_).symm.le.trans h
  intro p
  by_cases hp : p.val ∈ active a d n
  · exact (hg p hp).trans (ite_eq_left hp).symm
  rw [ite_eq_right hp]
  have hn' : ¬ 2 ≤ (a + idx a d n p.val*d).factorization p.val := by
    rwa [← idx_peak, ← mem_active ha]
  simp only [apTerm, apChoice, ite_eq_right hn', (apNull_null _ _).psi_eq_zero B,
    (apNull_null _ _).1, zero_mul, sub_zero]


end
open Real Finset
variable {d n} {p : ℕ}

theorem newWeight_lower {N : ℕ} (hn : 0<n) (W D : ℕ → ℕ) (hcert : Cert n N W D)
    (hp : p ∈ active a d n) :
    ((W (idx a d n p) : ℝ)/1000 + 2/3) * load a d n p ≤
      2*√(n:ℝ)*newWeight a d n p := by
  have h : 0 < √(n:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hm : (2:ℝ) ≤ peak a d n p := by exact_mod_cast (mem_filter.mp hp).2
  have h₁ := price_le hn (hcert.1 _ (idx_le a d n p))
  have h₂ : √3 * (peak a d n p:ℝ) / 2 ≤ √((peak a d n p:ℝ)^2-1) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow,mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith
  refine (mul_le_mul_of_nonneg_right h₁ (load_nonneg a d n p)).trans ?_
  unfold load newWeight
  rw [← mul_div_assoc,le_div_iff₀ h]
  have hk := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂
    (coeff_nonneg (√(n:ℝ)) (fee n (idx a d n p)))) (log_nat_nonneg p)
  linarith only [mul_le_mul_of_nonneg_right hk h.le]

def newGain (a d n : ℕ) (B : Band) (p : ℕ) : ℝ :=
  if hp : p.Prime then apTerm a d n B (idx a d n) (newWeight a d n)
    (newWeight_nonneg a d n) ⟨p,hp⟩ else 0

theorem newGain_lower {B : Band} {N : ℕ}
    (hn : 34≤n) (W D : ℕ → ℕ) (hcert : Cert n N W D)
    (hlo : B.lo = 1) (hhi : B.hi = 3*√(n:ℝ)) (hp : p ∈ active a d n) :
    (W (idx a d n p) : ℝ)/1000 * load a d n p ≤ √(n:ℝ)*newGain a d n B p := by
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
  have hg := psi_lower (F := F) (m := (peak a d n p:ℝ)) hlo hhi (by exact_mod_cast hm)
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
    <;> ring
  rw [he]
  linarith only [hh]

#print axioms newWeight_lower
#print axioms newGain_lower
end JSP546.Sharp

end
noncomputable section
namespace JSP546.Sharp
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open Real Finset

private theorem stable_aux {s H x A : ℝ} (hs : 5 ≤ s) (hH : 8 ≤ H) (hx : 0 ≤ x)
    (h : (2*s-2/3)*(H-0.9+x) ≤ 2*s*A) :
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

theorem exclude {a d n N : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d)
    (hn : 34≤n) (hN : n≤N) (hH : 10500≤a+n*d)
    (hp : ∀ p∈(block a d n).primeFactors, N<p → 2≤peak a d n p)
    (W D : ℕ → ℕ) (hcert : Cert n N W D) : False := by
  have hn' : 0<n := by omega
  have hs : 5 ≤ √(n:ℝ) := Real.le_sqrt_of_sq_le (by
    norm_num; exact_mod_cast (show 25≤n by omega))
  have hs' : 0 < √(n:ℝ) := by linarith
  have h8 : 8 ≤ log (a+n*d:ℕ) := by
    have h₀ := Real.log_le_log (by norm_num : (0:ℝ)<2^12)
      (show (2:ℝ)^12 ≤ (a+n*d:ℕ) by exact_mod_cast (show 2^12≤a+n*d by omega))
    rw [log_pow] at h₀
    norm_num only [Nat.cast_ofNat] at h₀
    linarith [Real.log_two_gt_d9]
  let B : Band := ⟨1,3*√(n:ℝ),zero_lt_one,by linarith⟩
  have hl := price_lower ha hc hn hN hH hp W D hcert
  have hW : 2*B.width + 2*(log (a+n*d:ℕ)/√(n:ℝ)) <
      ∑ p ∈ active a d n, newWeight a d n p := by
    rw [show B.width = 1-1/(3*√(n:ℝ)) by simp [B,Band.width]]
    apply stable_aux hs h8 (show 0 ≤ (a:ℝ)/(a+n*d:ℕ) by positivity)
    rw [mul_sum]
    refine hl.trans (sum_le_sum fun p hp' => ?_)
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤2/3))
      (load_nonneg _ _ _ _)).trans (newWeight_lower hn' W D hcert hp')
  have hupper := (active_spectral_limit ha hd hc hn' B hW (newGain a d n B)
    (fun p _ => by rw [newGain, dite_eq_left p.property]; rfl)).trans_lt (arch_upper ha hd hn rfl rfl)
  have hlow := hl.trans (sum_le_sum fun p hp' => newGain_lower (B:=B) hn W D hcert rfl rfl hp')
  rw [← mul_sum] at hlow
  have he : 2*√(n:ℝ)-2/3 = √(n:ℝ)*(2*(1-1/(3*√(n:ℝ)))) := by field_simp
  rw [he,mul_assoc] at hlow
  exact (not_le.mpr hupper) ((mul_le_mul_iff_right₀ hs').mp hlow)

#print axioms exclude
end JSP546.Sharp
