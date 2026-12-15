import JSP546.CyclicHeight

noncomputable section
namespace JSP546
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Real

namespace CyclicBound
open Fiber Shape
variable {F : Fiber} {T U V C m u : ℕ} {j : ℝ}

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
    (ft : FullAway m 1 T) (fu : FullAway u 30 U) (fv : FullAway u 30 V)
    (good : F.Valid m j) (huF : F.d ≤ u) (hd : 1 ≤ F.d) (he : F.expense 1 ≤ E)
    (hj : 2/F.d < j)
    (h1 : 9 + E + (1-1/F.d)*log 30 < j*(N*log 2))
    (h2 : log ((3:ℝ)^(2/F.d) + (4:ℝ)^(2/F.d)) + E + (1-1/F.d)*log 30 <
      (j-2/F.d)*(N*log 2)) : T < 2^N := by
  by_contra! h
  have hlo : (N:ℝ)*log 2 ≤ log T := by
    rw [← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast h)
  have hs : 0 ≤ 2/F.d := div_nonneg (by norm_num) F.d_pos.le
  have hb := estimate ht hu hv (show 0 < 30 by decide) cop eq ft fu fv good huF hd
    (le_max_left 9 _) ((term_bounds hs ht hu hv eq hle).trans (le_max_right _ _))
  rw [Nat.cast_ofNat] at hb
  rcases max_choice (9:ℝ) (2/F.d*log T+log ((3:ℝ)^(2/F.d)+(4:ℝ)^(2/F.d))) with h'|h'
  · rw [h'] at hb
    linarith only [hb, he, h1, mul_le_mul_of_nonneg_left hlo (hs.trans hj.le)]
  · rw [h'] at hb
    linarith only [hb, he, h2, mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr hj.le)]

set_option maxHeartbeats 2000000 in
theorem five_bound30 (ht : 0 < T) (hu : 0 < U) (hv : 0 < V)
    (cop : U.Coprime V) (eq : T+U=V) (hle : U ≤ 3*T)
    (ft : FullAway 5 1 T) (fu : FullAway 4 30 U) (fv : FullAway 4 30 V) :
    T < 2^126 := by
  apply fixed_bound ht hu hv cop eq hle ft fu fv (j := 0.56758) (F := four)
    (by exact_mod_cast valid4) (by norm_num [d_four]) (by norm_num [d_four]) expense_four
  all_goals
    simp only [d_four, Nat.cast_ofNat]
    beal_num

set_option maxHeartbeats 2000000 in
theorem seven_bound30 (ht : 0 < T) (hu : 0 < U) (hv : 0 < V)
    (cop : U.Coprime V) (eq : T+U=V) (hle : U ≤ 3*T)
    (ft : FullAway 7 1 T) (fu : FullAway 6 30 U) (fv : FullAway 6 30 V) :
    T < 2^83 := by
  apply fixed_bound ht hu hv cop eq hle ft fu fv (j := 0.4548) (F := six)
    (by exact_mod_cast valid6) (by norm_num [d_six]) (by norm_num [d_six]) expense_six
  all_goals
    simp only [d_six, Nat.cast_ofNat]
    beal_num

#print axioms five_bound30
#print axioms seven_bound30
end CyclicBound
end JSP546
