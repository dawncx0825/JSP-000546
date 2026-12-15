import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
The final comparison adapted to the spectral inequality in OpenAI's
Lean development. Here theta includes all primes up to n.
-/
namespace JSP546

noncomputable section
open Finset Real

def θ (n : ℕ) : ℝ :=
  ∑ p ∈ (range (n+1)).filter Nat.Prime, Real.log p

theorem θ_eq_log (n : ℕ) : θ n = Real.log (primorial n : ℝ) := by
  unfold θ primorial
  rw [Nat.cast_prod, Real.log_prod]
  intro p hp
  exact_mod_cast (mem_filter.mp hp).2.ne_zero

theorem θ_global (n : ℕ) : θ n ≤ 1.4 * (n:ℝ) := by
  rw [θ_eq_log]
  have h₁ := Real.log_le_log (Nat.cast_pos.mpr (primorial_pos n) : (0:ℝ) < ↑(primorial n))
    (show (primorial n:ℝ) ≤ (4:ℝ)^n by exact_mod_cast primorial_le_four_pow n)
  rw [Real.log_pow] at h₁
  rw [mul_comm]
  apply h₁.trans
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
  norm_num
  linarith [Real.log_two_lt_d9]

private lemma localTheta {n a b bits : ℕ} {t : ℝ} (ha : a ≤ n) (hb : n ≤ b)
    (h : (primorial b)^10 ≤ 2^bits) (ht : 0 ≤ t)
    (hk : (bits:ℝ)*0.694 ≤ 10*t*(a:ℝ)) : θ n ≤ t*(n:ℝ) := by
  have h₀ := (Nat.pow_le_pow_left (primorial_mono hb) 10).trans h
  have h₁ := Real.log_le_log (pow_pos (Nat.cast_pos.mpr (primorial_pos n) :
    (0:ℝ) < ↑(primorial n)) 10)
    (show (primorial n:ℝ)^10 ≤ (2:ℝ)^bits by exact_mod_cast h₀)
  rw [Real.log_pow, Real.log_pow, ← θ_eq_log] at h₁
  norm_num at h₁
  have h₂ := mul_le_mul_of_nonneg_left
    (show log 2 ≤ 0.694 by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg (α:=ℝ) bits)
  have h₃ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha : (a:ℝ) ≤ n) ht
  linarith

theorem θ_low {n : ℕ} (ha : 34 ≤ n) (hb : n ≤ 39) : θ n ≤ 0.82 * (n:ℝ) := by
  by_cases h : n ≤ 36
  · exact localTheta (bits:=380) ha h (by decide +kernel) (by norm_num) (by norm_num)
  exact localTheta (bits:=430) (a:=37) (by omega) hb (by decide +kernel) (by norm_num) (by norm_num)

theorem θ_high {n : ℕ} (ha : 100 ≤ n) (hb : n ≤ 124) : θ n ≤ 0.95 * (n:ℝ) := by
  by_cases h : n ≤ 106
  · exact localTheta (bits:=1350) ha h (by decide +kernel) (by norm_num) (by norm_num)
  by_cases h' : n ≤ 108
  · exact localTheta (bits:=1410) (a:=107) (by omega) h' (by decide +kernel) (by norm_num) (by norm_num)
  by_cases h'' : n ≤ 112
  · exact localTheta (bits:=1480) (a:=109) (by omega) h'' (by decide +kernel) (by norm_num) (by norm_num)
  exact localTheta (bits:=1545) (a:=113) (by omega) hb (by decide +kernel) (by norm_num) (by norm_num)

#print axioms θ_low
#print axioms θ_high
#print axioms θ_global

private def V (j A U s : ℝ) := (j*U-A)*s - 2*j + (j/2)*s⁻¹
private def R (s : ℝ) := 2 - s⁻¹/2

private lemma reciprocal_tangent {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    r⁻¹ - (r⁻¹)^2*(s-r) ≤ s⁻¹ := by
  field_simp
  nlinarith [sq_nonneg (s-r)]

private lemma bridge_aux {n H j A U t Z : ℝ} (r z : ℝ)
    (hr : 0 < r) (hn : r^2 ≤ n)
    (hH : j * log (2*n) ≤ H) (ht : Z ≤ t*n)
    (hlog : 4 ≤ log (2*n))
    (hcase : (0 ≤ V j A U r ∧ z ≤ log (2*n)) ∨
      (V j A U r ≤ 0 ∧ log (2*n) ≤ z))
    (hj : 0 ≤ j) (hA : 0 ≤ A) (hU : 0 ≤ U) (hUr : 2 ≤ U*r)
    (hv : 0 ≤ j*U-A-(j/2)*(r⁻¹)^2)
    (h0 : 0 ≤ V j A U r * z + A*r*(0.69-t) + 0.47*R r)
    (h1 : 0 ≤ (j*U-A-(j/2)*(r⁻¹)^2)*4 + A*(0.69-t)) :
    2*(1-1/(4*√n))*(H-0.47) ≤ U*√n*H - A/√n*(n*log n + Z) := by
  let s := √n
  let L := log (2*n)
  have hnn : 0 < n := (pow_pos hr 2).trans_le hn
  have he : s^2 = n := Real.sq_sqrt hnn.le
  have hrs : r ≤ s := by
    apply (mul_self_le_mul_self_iff hr.le (Real.sqrt_nonneg n)).mpr
    simpa [← pow_two, Real.sq_sqrt hnn.le] using hn
  have hs : 0 < s := hr.trans_le hrs
  have hgap : 0 ≤ s-r := sub_nonneg.mpr hrs
  have hinv : s⁻¹ ≤ r⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hr hrs
  have hR : R r ≤ R s := by unfold R; linarith
  have hU' : R s ≤ U*s := by
    unfold R
    linarith only [mul_le_mul_of_nonneg_left hrs hU, hUr, inv_pos.mpr hs]
  have hV : V j A U r + (j*U-A-(j/2)*(r⁻¹)^2)*(s-r) ≤ V j A U s := by
    unfold V
    linarith only [mul_le_mul_of_nonneg_left (reciprocal_tangent hr hs)
      (show 0 ≤ j/2 by linarith)]
  have hVL : V j A U r * z ≤ V j A U r * L := by
    rcases hcase with ⟨h,h'⟩|⟨h,h'⟩
    · exact mul_le_mul_of_nonneg_left h' h
    · exact mul_le_mul_of_nonpos_left h' h
  have hL : 4 ≤ L := hlog
  have hG : 0 ≤ V j A U s * L + A*s*(log 2-t) + 0.47*R s := by
    have hla := mul_le_mul_of_nonneg_left hL (mul_nonneg hv hgap)
    have hlb := mul_le_mul_of_nonneg_right hV (show 0 ≤ L by linarith)
    have hlc := mul_le_mul_of_nonneg_left (show 0.69 ≤ log 2 by linarith [Real.log_two_gt_d9])
      (mul_nonneg hA hs.le)
    linarith only [hla, hlb, hlc, h0, hVL, hR, mul_nonneg h1 hgap]
  have hz : A/s*(n*log n + Z) ≤ A*s*(L-log 2+t) := by
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_right ht (n*log n))
      (div_nonneg hA hs.le)) (le_of_eq ?_)
    have hlog' : L = log 2 + log n := Real.log_mul (by norm_num) hnn.ne'
    rw [hlog']
    have hp : n*log n + t*n = s^2*(log n+t) := by rw [he]; ring
    rw [hp]
    field_simp
    <;> ring
  have hmain : R s * (H-0.47) ≤ U*s*H - A/s*(n*log n + Z) := by
    have hhl : j*L ≤ H := hH
    have hv' : V j A U s = j*(U*s-R s)-A*s := by unfold V R; ring
    rw [hv'] at hG
    linarith only [hz, hG, mul_le_mul_of_nonneg_left hhl (sub_nonneg.mpr hU')]
  have hr' : 2*(1-1/(4*√n)) = R s := by unfold R s; ring
  rw [hr']
  exact hmain

set_option maxHeartbeats 1200000 in
/-- The final inequality for the normalized finite-place estimate. -/
theorem bridgeComparison (n : ℕ) (H j A U : ℝ)
    (hcase : (j = 3 ∧ A = 0.548 ∧ U = 0.508 ∧ 34 ≤ n) ∨
      (j = 2 ∧ A = 0.474 ∧ U = 0.436 ∧ 100 ≤ n))
    (hH : j * log (2*(n:ℝ)) ≤ H) :
    2*(1-1/(4*√(n:ℝ)))*(H-0.47) ≤ U*√(n:ℝ)*H - A/√(n:ℝ)*((n:ℝ)*log n + θ n) := by
  have hn : (34:ℝ) ≤ (n:ℝ) := by
    exact_mod_cast (show 34 ≤ n by rcases hcase with h|h <;> omega)
  have hl : 4 ≤ log (2*(n:ℝ)) := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^6)
      (show (2:ℝ)^6 ≤ 2*(n:ℝ) by linarith)
    rw [Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_gt_d9]
  rcases hcase with ⟨rfl,rfl,rfl,hmin⟩|⟨rfl,rfl,rfl,hmin⟩
  · by_cases h : n ≤ 39
    · have hn' : (n:ℝ) ≤ 39 := by exact_mod_cast h
      have hu : log (2*(n:ℝ)) ≤ 5 := by
        have h' := Real.log_le_log (show (0:ℝ) < 2*(n:ℝ) by linarith)
          (show 2*(n:ℝ) ≤ (2:ℝ)^7 by linarith)
        rw [log_pow] at h'
        norm_num at h'
        linarith [Real.log_two_lt_d9]
      apply bridge_aux 5.83 5 (by norm_num) (by linarith) hH (θ_low hmin h) hl
        (.inr ⟨by norm_num [V], hu⟩) <;> norm_num [V,R]
    · have hn' : (40:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show 40 ≤ n by omega)
      apply bridge_aux 6.32 4 (by norm_num) (by linarith) hH (θ_global n) hl
        (.inl ⟨by norm_num [V], hl⟩) <;> norm_num [V,R]
  · by_cases h : n ≤ 124
    · have hn' : (100:ℝ) ≤ (n:ℝ) := by exact_mod_cast hmin
      have hl' : 5 ≤ log (2*(n:ℝ)) := by
        have h' := Real.log_le_log (by norm_num : (0:ℝ) < 2*3^4)
          (show (2:ℝ)*3^4 ≤ 2*(n:ℝ) by linarith)
        rw [log_mul (by norm_num) (by norm_num), log_pow] at h'
        norm_num at h'
        linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
      apply bridge_aux 10 5 (by norm_num) (by linarith) hH (θ_high hmin h) hl
        (.inl ⟨by norm_num [V], hl'⟩) <;> norm_num [V,R]
    · have hn' : (125:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show 125 ≤ n by omega)
      have hl' : 5.45 ≤ log (2*(n:ℝ)) := by
        have h' := Real.log_le_log (by norm_num : (0:ℝ) < 3^5)
          (show (3:ℝ)^5 ≤ 2*(n:ℝ) by linarith)
        rw [log_pow] at h'
        norm_num at h'
        linarith [Real.log_three_gt_d9]
      apply bridge_aux 11.18 5.45 (by norm_num) (by linarith) hH (θ_global n) hl
        (.inl ⟨by norm_num [V], hl'⟩) <;> norm_num [V,R]

#print axioms bridgeComparison

private lemma feeComparison {n r A U : ℝ} (hr : 0 < r) (hn : r ≤ n)
    (h : 0.433*(1/12+1/(4*r)+1/(6*r^2)) ≤ A-U) :
    0.433*(1/12+1/(4*n)+1/(6*n^2)) ≤ A-U := by
  have h₁ := one_div_le_one_div_of_le (by positivity : 0 < 4*r)
    (show 4*r ≤ 4*n by linarith)
  have h₂ := one_div_le_one_div_of_le (by positivity : 0 < 6*r^2)
    (show 6*r^2 ≤ 6*n^2 by nlinarith)
  linarith

/-- Comparison directly in the coefficients of the load and fee terms. -/
theorem bridgeComparisonRaw (n : ℕ) (H j c : ℝ)
    (hcase : (j = 3 ∧ c = 0.44 ∧ 34 ≤ n) ∨ (j = 2 ∧ c = 0.366 ∧ 100 ≤ n))
    (hH : j * log (2*(n:ℝ)) ≤ H) :
    2*(1-1/(4*√(n:ℝ)))*(H-0.47) ≤
      (c+0.433/4)/√(n:ℝ)*((n:ℝ)*(H-log n)-θ n) -
      0.433*√(n:ℝ)*H*(1/12+1/(4*(n:ℝ))+1/(6*(n:ℝ)^2)) := by
  have hn : (34:ℝ) ≤ (n:ℝ) := by
    exact_mod_cast (show 34 ≤ n by rcases hcase with h|h <;> omega)
  have hn0 : (0:ℝ) < n := by linarith
  have hs : 0 < √(n:ℝ) := Real.sqrt_pos.mpr hn0
  have hlog : 4 ≤ log (2*(n:ℝ)) := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^6)
      (show (2:ℝ)^6 ≤ 2*(n:ℝ) by linarith)
    rw [Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_gt_d9]
  have hj : 2 ≤ j := by rcases hcase with h|h <;> linarith [h.1]
  have hH' := (mul_le_mul_of_nonneg_right hj (show 0 ≤ log (2*(n:ℝ)) by linarith)).trans hH
  have hH0 : 0 ≤ H := by linarith
  have hgap : 1.4 ≤ H - log n := by
    linarith [Real.log_le_log hn0 (show (n:ℝ) ≤ 2*(n:ℝ) by linarith)]
  have hb : 0 ≤ (n:ℝ)*(H-log n)-θ n := by
    linarith only [θ_global n, mul_le_mul_of_nonneg_left hgap hn0.le]
  obtain ⟨A,U,cs,ca,fee⟩ : ∃ A U : ℝ,
      ((j=3 ∧ A=0.548 ∧ U=0.508 ∧ 34 ≤ n) ∨ (j=2 ∧ A=0.474 ∧ U=0.436 ∧ 100 ≤ n)) ∧
      A ≤ c+0.433/4 ∧
      0.433*(1/12+1/(4*(n:ℝ))+1/(6*(n:ℝ)^2)) ≤ A-U := by
    rcases hcase with ⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩
    · exact ⟨0.548,0.508,.inl ⟨rfl,rfl,rfl,h⟩,by norm_num,
        feeComparison (by norm_num) hn (by norm_num)⟩
    · have hn' : (100:ℝ) ≤ (n:ℝ) := by exact_mod_cast h
      exact ⟨0.474,0.436,.inr ⟨rfl,rfl,rfl,h⟩,by norm_num,
        feeComparison (by norm_num) hn' (by norm_num)⟩
  refine (bridgeComparison n H j A U cs hH).trans ?_
  have split : U*√(n:ℝ)*H - A/√(n:ℝ)*((n:ℝ)*log n + θ n) =
      A/√(n:ℝ)*((n:ℝ)*(H-log n)-θ n) - (A-U)*√(n:ℝ)*H := by
    field_simp
    rw [Real.sq_sqrt hn0.le]
    ring
  rw [split]
  have h₁ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ca hs.le) hb
  have h₂ := mul_le_mul_of_nonneg_right fee (mul_nonneg hs.le hH0)
  linarith only [h₁, h₂]

#print axioms bridgeComparisonRaw
end
end JSP546
