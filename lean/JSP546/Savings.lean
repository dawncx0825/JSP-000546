import JSP546.Active
import JSP546.Xi

noncomputable section
open Finset Real
namespace JSP546

def u (n i : ℕ) : ℝ := (i:ℝ)/n*(1-(i:ℝ)/n)

lemma u_nonneg {n i : ℕ} (hn : 0 < n) (hi : i ≤ n) : 0 ≤ u n i := by
  apply mul_nonneg (by positivity)
  exact sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr hi))

lemma u_le (n i : ℕ) : u n i ≤ 1/4 := by
  unfold u
  nlinarith [sq_nonneg ((i:ℝ)/n-1/2)]

lemma u_sum (n : ℕ) (hn : 0 < n) :
    ∑ i ∈ range (n+1), u n i = ((n:ℝ)^2-1)/(6*n) := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have h (k : ℕ) : ∑ i ∈ range (k+1), u n i =
      (k:ℝ)*(k+1)*(3*n-2*k-1)/(6*n^2) := by
    induction k with
    | zero => simp [u]
    | succ k ih =>
      rw [sum_range_succ, ih, u]
      push_cast
      field_simp
      ring
  rw [h]
  field_simp
  ring

lemma u_fee {n : ℕ} (hn : 0 < n) (i : ℕ) :
    u n i ≤ log (√(n:ℝ)) - log (apNorm ((n:ℝ)/2) i)/2 := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hpos : 0 < apNorm ((n:ℝ)/2) i := by unfold apNorm; positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hpos hn0)
  rw [Real.log_div hpos.ne' hn0.ne'] at h
  have hu : apNorm ((n:ℝ)/2) i/n = 1-2*u n i := by
    unfold apNorm u
    field_simp
    ring
  rw [hu] at h
  rw [Real.log_sqrt hn0.le]
  linarith

lemma sum_by_index (a d n : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ active a d n, f (idx a d n p) * load a d n p =
    ∑ i ∈ range (n+1), f i *
      ∑ p ∈ (active a d n).filter (fun p => idx a d n p = i), load a d n p := by
  simp only [sum_filter, mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm (s := range (n+1))]
  apply sum_congr rfl
  intro p _
  simp [Nat.lt_succ_of_le (idx_le a d n p)]

theorem savings {a d n : ℕ} (ha : 0 < a) (hn : 0 < n) :
    log (a+n*d : ℕ) * (((n:ℝ)^2-1)/(6*n)) -
      (((n:ℝ)+1)*log (a+n*d : ℕ) - ∑ p ∈ active a d n, load a d n p)/4 ≤
      ∑ p ∈ active a d n, u n (idx a d n p) * load a d n p := by
  have h := sum_le_sum (s := range (n+1)) (fun i _ =>
    mul_le_mul_of_nonneg_left (load_per_index ha d n i) (sub_nonneg.mpr (u_le n i)))
  rw [← sum_by_index a d n (fun i => 1/4-u n i)] at h
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, ← Finset.sum_mul, sum_const,
    nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one, u_sum n hn] at h
  rw [Nat.cast_add]
  linarith only [h]

#print axioms savings
#print axioms u_fee
end JSP546
