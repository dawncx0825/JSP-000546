import JSP546.Active
import JSP546.BridgeStable
open Finset Nat
noncomputable section
namespace JSP546

theorem active_bound {a d n y l : ℕ} {c : ℝ} (f : ℕ → ℝ)
    (ha : 0 < a) (hc : a.Coprime d) (hn : 0 < n)
    (eq : block a d n = y^l) (hl : 2 ≤ l) (hc0 : 0 ≤ c)
    (hsmall : ∀ m : ℕ, c*m ≤ (if 2 ≤ m then f m else 0) + c)
    (hlarge : ∀ m : ℕ, l ≤ m → c*m ≤ f m) :
    c*((n:ℝ)*(Real.log (a+n*d : ℕ) - Real.log n) - θ n) ≤
      ∑ p ∈ active a d n, f (peak a d n p) * Real.log p := by
  let S := (block a d n).primeFactors
  have aux (p : ℕ) (h : p ∈ S) :
      c*((peak a d n p : ℝ)*Real.log p) ≤
      (if 2 ≤ peak a d n p then f (peak a d n p)*Real.log p else 0)
        + c*(if p ≤ n then Real.log p else 0) := by
    by_cases hpn : p ≤ n
    · rw [ite_eq_left hpn]
      simpa only [add_mul, mul_assoc, ite_mul, zero_mul] using
        mul_le_mul_of_nonneg_right (hsmall (peak a d n p)) (log_nat_nonneg p)
    · have hm := peak_large ha hc eq h (by omega)
      rw [ite_eq_left (hl.trans hm), ite_eq_right hpn, mul_zero, add_zero, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hlarge _ hm) (log_nat_nonneg p)
  have hsum := sum_le_sum aux
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← sum_filter, ← sum_filter] at hsum
  have ht : (∑ p ∈ S.filter (· ≤ n), Real.log p) ≤ θ n := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨h,hp⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), (mem_primeFactors.mp h).1⟩
    · exact fun p _ _ => log_nat_nonneg p
  rw [mul_sub, sub_le_iff_le_add]
  exact ((mul_le_mul_of_nonneg_left (peak_mass ha hc hn) hc0).trans hsum).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht hc0))

theorem active_mass {a d n y l : ℕ}
    (ha : 0 < a) (hc : a.Coprime d) (hn : 0 < n)
    (eq : block a d n = y^l) (hl : 2 ≤ l) :
    (n:ℝ)*(Real.log (a+n*d : ℕ) - Real.log n) - θ n ≤
      ∑ p ∈ active a d n, load a d n p := by
  simpa only [one_mul, load] using active_bound (fun m => (m:ℝ)) ha hc hn eq hl
    (show (0:ℝ) ≤ 1 by norm_num)
    (by intro m; split <;> simp; omega) (by simp)

theorem score_two_strong {m : ℕ} (hm : 2 ≤ m) :
    (0.366:ℝ)*m ≤ score m := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  rw [score, le_sub_iff_add_le]
  apply Real.le_sqrt_of_sq_le
  nlinarith

theorem active_score {a d n y l : ℕ} {c : ℝ}
    (ha : 0 < a) (hc : a.Coprime d) (hn : 0 < n)
    (eq : block a d n = y^l)
    (hcase : (c = 0.44 ∧ 3 ≤ l) ∨ (c = 0.366 ∧ 2 ≤ l)) :
    c*((n:ℝ)*(Real.log (a+n*d : ℕ) - Real.log n) - θ n) ≤
      ∑ p ∈ active a d n, score (peak a d n p) * Real.log p := by
  have hc0 : 0 ≤ c := by rcases hcase with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num
  apply active_bound score ha hc hn eq (by rcases hcase with h|h <;> omega) hc0
  · intro m
    split
    next hm =>
      rcases hcase with ⟨rfl,_⟩|⟨rfl,_⟩
      · by_cases h3 : 3 ≤ m
        · linarith [score_three h3]
        · have e : m = 2 := by omega
          subst m
          have h := score_two (m:=2) le_rfl
          norm_num at h ⊢
          linarith
      · linarith [score_two_strong hm]
    next hm =>
      simpa using mul_le_mul_of_nonneg_left
        (show (m:ℝ) ≤ 1 by exact_mod_cast (show m ≤ 1 by omega)) hc0
  · intro m hm
    rcases hcase with ⟨rfl,hl⟩|⟨rfl,hl⟩
    · exact score_three (hl.trans hm)
    · exact score_two_strong (hl.trans hm)

theorem active_weight {a d n y l : ℕ}
    (ha : 0 < a) (hc : a.Coprime d) (hn : 34 ≤ n)
    (eq : block a d n = y^l) (hl : 2 ≤ l)
    (hH : 2*Real.log (2*(n:ℝ)) ≤ Real.log (a+n*d : ℕ)) :
    2*(1-1/(4*Real.sqrt n))+2*(Real.log (a+n*d : ℕ)/(2*Real.sqrt n)) <
      ∑ p ∈ active a d n, primeWeight a d n p := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have h := (bridge_mass hn hH).trans (active_mass ha hc (by omega) eq hl)
  have hw := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 0.433)) hs.le).trans
    (weight_lower a d n)
  rw [show ∀ x : ℝ, 2*(x/(2*Real.sqrt n)) = x/Real.sqrt n by intro x; ring]
  linarith only [hw,bridge_stability hn hH,show (0:ℝ) < 1/(4*Real.sqrt n) by positivity]

#print axioms active_score
#print axioms active_weight
end JSP546
