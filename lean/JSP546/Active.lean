import JSP546.Score

noncomputable section
open Finset Nat
namespace JSP546

def idx (a d n p : ℕ) := (peak_witness a d n p).choose
lemma idx_le (a d n p : ℕ) : idx a d n p ≤ n :=
  (peak_witness a d n p).choose_spec.1
lemma idx_peak (a d n p : ℕ) :
    peak a d n p = (a + idx a d n p * d).factorization p :=
  (peak_witness a d n p).choose_spec.2

def active (a d n : ℕ) :=
  (block a d n).primeFactors.filter fun p => 2 ≤ peak a d n p

def load (a d n p : ℕ) : ℝ := (peak a d n p : ℝ) * Real.log p

def primeWeight (a d n p : ℕ) : ℝ :=
  Real.sqrt ((peak a d n p : ℝ)^2-1) * Real.log p / (2*Real.sqrt n)

theorem log_nat_nonneg (p : ℕ) : 0 ≤ Real.log p := by
  by_cases h : p = 0
  · simp [h]
  exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))

theorem primeWeight_nonneg (a d n p : ℕ) : 0 ≤ primeWeight a d n p :=
  div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (log_nat_nonneg _)) (by positivity)

lemma load_nonneg (a d n p : ℕ) : 0 ≤ load a d n p :=
  mul_nonneg (Nat.cast_nonneg _) (log_nat_nonneg p)

theorem mem_active {a d n p : ℕ} (ha : 0 < a) :
    p ∈ active a d n ↔ 2 ≤ peak a d n p := by
  simp only [active, mem_filter, and_iff_right_iff_imp]
  intro h
  have hlt : 0 < (a + idx a d n p * d).factorization p := by
    rw [← idx_peak]
    omega
  have hh := hlt.ne'
  rw [Ne, factorization_eq_zero_iff, not_or, not_not, not_or, not_not] at hh
  exact mem_primeFactors.mpr ⟨hh.1,
    hh.2.1.trans (dvd_prod_of_mem (fun i => a+i*d)
      (mem_range.mpr (Nat.lt_succ_of_le (idx_le a d n p)))), (block_pos ha d n).ne'⟩

lemma primeWeight_upper (a d n p : ℕ) :
    primeWeight a d n p ≤ load a d n p / (2*Real.sqrt n) := by
  unfold primeWeight load
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (log_nat_nonneg p)
  exact (Real.sqrt_le_iff.mpr ⟨by positivity, by linarith⟩)

lemma primeWeight_lower {a d n p : ℕ} (hp : p ∈ active a d n) :
    0.433 * load a d n p / Real.sqrt n ≤ primeWeight a d n p := by
  have hm : (2:ℝ) ≤ peak a d n p := by exact_mod_cast (mem_filter.mp hp).2
  have h : 0.866 * (peak a d n p:ℝ) ≤ Real.sqrt ((peak a d n p:ℝ)^2-1) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  unfold primeWeight load
  rw [← div_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right h (log_nat_nonneg p)]

theorem load_per_index {a : ℕ} (ha : 0 < a) (d n i : ℕ) :
    ∑ p ∈ (active a d n).filter (fun p => idx a d n p = i), load a d n p ≤
      Real.log (a+n*d : ℕ) := by
  by_cases hi : i ≤ n
  · refine le_trans ?_ (Real.log_le_log (Nat.cast_pos.mpr (show 0 < a+i*d by omega))
      (Nat.cast_le.mpr (Nat.add_le_add_left (Nat.mul_le_mul_right d hi) a)))
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (prime_logs_le (show 0 < a+i*d by omega) _)
    intro p hp
    rw [load, idx_peak, (mem_filter.mp hp).2]
  · have he : (active a d n).filter (fun p => idx a d n p = i) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact hi ((mem_filter.mp hp).2 ▸ idx_le a d n p)
    rw [he, sum_empty]
    exact log_nat_nonneg _

theorem weight_per_index {a : ℕ} (ha : 0 < a) (d n i : ℕ) :
    ∑ p ∈ (active a d n).filter (fun p => idx a d n p = i), primeWeight a d n p ≤
      Real.log (a+n*d : ℕ)/(2*Real.sqrt n) := by
  refine (sum_le_sum (fun p _ => primeWeight_upper a d n p)).trans ?_
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  exact div_le_div_of_nonneg_right (load_per_index ha d n i) (by positivity)

theorem weight_lower (a d n : ℕ) :
    0.433*(∑ p ∈ active a d n, load a d n p)/Real.sqrt n ≤
      ∑ p ∈ active a d n, primeWeight a d n p := by
  rw [mul_sum, div_eq_mul_inv, Finset.sum_mul]
  exact sum_le_sum fun p hp => by simpa only [div_eq_mul_inv] using primeWeight_lower hp

#print axioms weight_lower
#print axioms weight_per_index
end JSP546
