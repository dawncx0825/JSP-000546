import JSP546.FullAway
import OAI.NumberTheory.Beal.SpectralBound.Inequality
import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
import OAI.NumberTheory.Beal.Cyclic.Bridge
import OAI.NumberTheory.Beal.Cyclic.FiberNumbers
import OAI.NumberTheory.Beal.Numerics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-!
Cyclic spectral bounds with a set of exceptional primes on two terms.
The local construction follows OpenAI/math, Beal/Cyclic/Rational.lean,
with a valuation-dependent cost in place of a constant fraction of log U.
-/

noncomputable section
namespace JSP546
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Real

namespace CyclicBound
open Fiber Shape
variable {F : Fiber} {T U V C m u : ℕ} {j : ℝ}

private def ν (p : Nat.Primes) (U : ℕ) : ℝ := U.factorization p.val

private lemma coprime_min (p : Nat.Primes) (hu : 0 < U) (hv : 0 < V) (h : U.Coprime V) :
    min (ν p U) (ν p V) = 0 := by
  unfold ν
  rw [← Nat.cast_min]
  change ((((U.factorization ⊓ V.factorization) : ℕ →₀ ℕ) p.val : ℕ) : ℝ) = 0
  rw [← Nat.factorization_gcd hu.ne' hv.ne', h.gcd_eq_one]
  simp

private lemma pays (p : Nat.Primes) (hu : 0 < U) (hc : 0 < C)
    (full : FullAway u C U) (huF : F.d ≤ u) (hd : 1 ≤ F.d) :
    F.Pays (U : PadicAlgCl p.val) (ν p U) ((1 - 1/F.d) * ν p C) := by
  have hone : JExact (U : PadicAlgCl p.val) (ν p U) (ν p U - 1) := by
    rw [ν, Nat.factorization_def _ p.property]
    exact .natCast hu.ne'
  have h0 := sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hd)
  rw [div_one] at h0
  have hn : 0 ≤ (1 - 1/F.d) * ν p C := mul_nonneg h0 (Nat.cast_nonneg _)
  refine ⟨Nat.cast_nonneg _, hone, ?_⟩
  by_cases hp : p.val ∣ U
  · refine hone.mono (sub_le_sub_left ?_ _)
    by_cases hpc : p.val ∣ C
    · have h1 : 1 ≤ ν p U := Nat.one_le_cast.mpr (p.property.factorization_pos_of_dvd hu.ne' hp)
      have h2 : 1 ≤ ν p C := Nat.one_le_cast.mpr (p.property.factorization_pos_of_dvd hc.ne' hpc)
      linarith only [le_mul_of_one_le_right h0 h2, div_le_div_of_nonneg_right h1 F.d_pos.le]
    · exact le_add_of_nonneg_of_le hn ((one_le_div F.d_pos).mpr
        (huF.trans (Nat.cast_le.mpr (full _ p.property hpc hp))))
  · have hz : ν p U = 0 := by simp [ν, Nat.factorization_eq_zero_of_not_dvd hp]
    rw [hz] at hone ⊢
    have hunit : JExact (U : PadicAlgCl p.val) 0 0 := (JBound.natCast U).exact hone.val
    apply hunit.mono
    rw [zero_div, add_zero]
    exact sub_le_self _ hn

theorem estimate (ht : 0 < T) (hu : 0 < U) (hv : 0 < V) (hc : 0 < C)
    (cop : U.Coprime V) (eq : T+U=V)
    (ft : FullAway m 1 T) (fu : FullAway u C U) (fv : FullAway u C V)
    (good : F.Valid m j) (huF : F.d ≤ u) (hd : 1 ≤ F.d) {A : ℝ} (big : 9 ≤ A)
    (top : log ((U : ℝ) ^ (2 / F.d) + (V : ℝ) ^ (2 / F.d)) ≤ A) :
    j*log T ≤ A + F.expense 1 + (1-1/F.d)*log C := by
  have fam : F.Family (fun _ : Unit => (V : Qbar)) (fun _ => (U : Qbar)) := by
    refine ⟨fun _ => by exact_mod_cast hv.ne', fun _ => by exact_mod_cast hu.ne',
      fun _ => by exact_mod_cast (show V ≠ U by omega), fun _ _ h => ?_, by simp⟩
    have hh := neg_eq_iff_add_eq_zero.mp h.symm
    exact (Nat.cast_ne_zero (R := Qbar)).mpr (show U+V ≠ 0 by omega)
      (by simpa [Nat.cast_add] using hh)
  rw [← sub_le_iff_le_add, ← Fintype.card_unit]
  refine Fiber.bound (global_of_spectral @Spectral.inequality localBridge) good fam
    (((HasPrimeSum.factorization T).const_mul j).sub
      ((HasPrimeSum.factorization C).const_mul (1-1/F.d))) big ?_ ?_
  · intro σ i
    simpa [arch, add_comm] using top
  · intro p σ
    rw [map_natCast, map_natCast]
    have inp : F.Input m j (V : PadicAlgCl p.val) U
        (j * ν p T - (1-1/F.d) * ν p C) := by
      refine .mk (pays p hv hc fv huF hd) (pays p hu hc fu huF hd)
        (coprime_min p hv hu cop.symm) (t := ν p T) ?_ ?_ ?_ le_rfl
      · rw [← eq, Nat.cast_add, add_sub_cancel_right, ν, Nat.factorization_def T p.property]
        exact .natCast ht.ne'
      · by_cases hp : p.val ∣ T
        · exact Or.inr (Nat.cast_le.mpr (ft _ p.property p.property.not_dvd_one hp))
        · left; simp [ν, Nat.factorization_eq_zero_of_not_dvd hp]
      · exact mul_nonneg (sub_nonneg.mpr ((div_le_self (by norm_num : (0:ℝ) ≤ 1) hd)))
          (Nat.cast_nonneg _)
    exact ⟨fun _ => _, fun _ => inp, by simp [ν]⟩

set_option maxHeartbeats 2000000 in
theorem valid4 : four.Valid 5 0.56758 := by
  constructor <;> simp [unitGain, q, minM, s, score, weightLog, same, cap] <;> beal_num

set_option maxHeartbeats 2000000 in
theorem valid6 : six.Valid 7 0.4548 := by
  constructor <;> simp [unitGain, q, minM, s, score, weightLog, same, cap] <;> beal_num

private theorem term_bounds {s : ℝ} (hs : 0 ≤ s) (ht : 0 < T) (hu : 0 < U)
    (hv : 0 < V) (eq : T+U=V) (hle : U ≤ 3*T) :
    log ((U:ℝ)^s + (V:ℝ)^s) ≤ s*log T + log ((3:ℝ)^s + (4:ℝ)^s) := by
  have h1 : (U:ℝ) ≤ 3*T := by exact_mod_cast hle
  have h2 : (V:ℝ) ≤ 4*T := by exact_mod_cast (show V ≤ 4*T by omega)
  rw [← log_rpow (by positivity : (0:ℝ) < T), ← log_mul (by positivity) (by positivity),
    mul_add, mul_comm ((T:ℝ)^s), mul_comm ((T:ℝ)^s), ← Real.mul_rpow (by norm_num) (by positivity),
    ← Real.mul_rpow (by norm_num) (by positivity)]
  exact Real.log_le_log (by positivity) (add_le_add
    (Real.rpow_le_rpow (by positivity) h1 hs) (Real.rpow_le_rpow (by positivity) h2 hs))

private theorem fixed_bound {N : ℕ} {E : ℝ}
    (ht : 0 < T) (hu : 0 < U) (hv : 0 < V)
    (cop : U.Coprime V) (eq : T+U=V) (hle : U ≤ 3*T)
    (ft : FullAway m 1 T) (fu : FullAway u 6 U) (fv : FullAway u 6 V)
    (good : F.Valid m j) (huF : F.d ≤ u) (hd : 1 ≤ F.d) (he : F.expense 1 ≤ E)
    (hj : 2/F.d < j)
    (h1 : 9 + E + (1-1/F.d)*log 6 < j*(N*log 2))
    (h2 : log ((3:ℝ)^(2/F.d) + (4:ℝ)^(2/F.d)) + E + (1-1/F.d)*log 6 <
      (j-2/F.d)*(N*log 2)) : T < 2^N := by
  by_contra! h
  have hlo : (N:ℝ)*log 2 ≤ log T := by
    rw [← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast h)
  have hs : 0 ≤ 2/F.d := div_nonneg (by norm_num) F.d_pos.le
  have hb := estimate ht hu hv (show 0 < 6 by decide) cop eq ft fu fv good huF hd
    (le_max_left 9 _) ((term_bounds hs ht hu hv eq hle).trans (le_max_right _ _))
  rw [Nat.cast_ofNat] at hb
  rcases max_choice (9:ℝ) (2/F.d*log T+log ((3:ℝ)^(2/F.d)+(4:ℝ)^(2/F.d))) with h'|h'
  · rw [h'] at hb
    linarith only [hb, he, h1, mul_le_mul_of_nonneg_left hlo (hs.trans hj.le)]
  · rw [h'] at hb
    linarith only [hb, he, h2, mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr hj.le)]

set_option maxHeartbeats 2000000 in
theorem five_bound (ht : 0 < T) (hu : 0 < U) (hv : 0 < V)
    (cop : U.Coprime V) (eq : T+U=V) (hle : U ≤ 3*T)
    (ft : FullAway 5 1 T) (fu : FullAway 4 6 U) (fv : FullAway 4 6 V) :
    T < 2^100 := by
  apply fixed_bound ht hu hv cop eq hle ft fu fv (j := 0.56758) (F := four)
    (by exact_mod_cast valid4) (by norm_num [d_four]) (by norm_num [d_four]) expense_four
  all_goals
    simp only [d_four, Nat.cast_ofNat]
    beal_num

set_option maxHeartbeats 2000000 in
theorem seven_bound (ht : 0 < T) (hu : 0 < U) (hv : 0 < V)
    (cop : U.Coprime V) (eq : T+U=V) (hle : U ≤ 3*T)
    (ft : FullAway 7 1 T) (fu : FullAway 6 6 U) (fv : FullAway 6 6 V) :
    T < 2^67 := by
  apply fixed_bound ht hu hv cop eq hle ft fu fv (j := 0.4548) (F := six)
    (by exact_mod_cast valid6) (by norm_num [d_six]) (by norm_num [d_six]) expense_six
  all_goals
    simp only [d_six, Nat.cast_ofNat]
    beal_num

#print axioms five_bound
#print axioms seven_bound
end CyclicBound
end JSP546
