import JSP546.OddDef
import JSP546.SharpTerm

/-! Weighted prime-factor accounting with one maximal valuation set aside. -/
namespace JSP546.OddSharp
open Finset Real JSP546.Sharp
noncomputable section

/-- A peak of valuation two uses one of the units budgeted by the local loss. -/
def load' (a d n p : ℕ) : ℝ :=
  (if peak a d n p=2 then (1:ℝ) else (peak a d n p:ℝ))*log p

private def used (m : ℕ) : ℕ := if m=2 then 1 else m

private def mass (a d n : ℕ) (W : ℕ → ℕ) (p : ℕ) : ℕ :=
  ∑ i ∈ range (n+1), W i * (a+i*d).factorization p

private lemma mass_le {H₀ : ℝ} {a d n N p : ℕ} (ha : 0<a) (hc : a.Coprime d) (hN : n≤N)
    (hp : N<p → 3≤peak a d n p) (hpr : p.Prime) (W D : ℕ → ℕ) (hcert : Cert n N W D H₀) :
    mass a d n W p ≤ (if p≤N then D p else 0) +
      (if 2≤peak a d n p then W (idx a d n p) * used (peak a d n p) else 0) := by
  let t := idx a d n p
  have ht : t ≤ n := idx_le a d n p
  have ht' : t ∈ range (n+1) := mem_range.mpr (by omega)
  have bound : mass a d n W p ≤ W t * peak a d n p +
      ∑ i ∈ range (n+1), W i * (i-t+(t-i)).factorization p := by
    calc
      _ ≤ ∑ i ∈ range (n+1), ((if t=i then W t * peak a d n p else 0) +
          W i * (i-t+(t-i)).factorization p) := by
        refine sum_le_sum fun i hi => ?_
        have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
        by_cases he : t = i
        · subst i
          rw [ite_eq_left rfl]
          exact (Nat.mul_le_mul_left _ (valuation_le_peak ht)).trans (Nat.le_add_right _ _)
        rw [ite_eq_right he,zero_add]
        refine Nat.mul_le_mul_left _ ?_
        let e := (a+i*d).factorization p
        have di : p ^ e ∣ a+i*d :=
          (hpr.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
        have dt : p ^ e ∣ a+t*d :=
          (hpr.pow_dvd_iff_le_factorization (by omega)).mpr
            ((valuation_le_peak (n:=n) hi').trans_eq (idx_peak a d n p))
        exact (hpr.pow_dvd_iff_le_factorization (by omega : i-t+(t-i) ≠ 0)).mp
          (dvd_add (common_dvd_gap hc di dt) (common_dvd_gap hc dt di))
      _ = _ := by rw [sum_add_distrib,sum_ite_eq,ite_eq_left ht']
  by_cases h : p≤N
  · rw [ite_eq_left h]
    have hD := hcert.2.1 p h hpr t ht
    unfold Loss at hD
    split_ifs with hpeak
    · change _ ≤ D p + W t * used (peak a d n p)
      by_cases he : peak a d n p = 2
      · rw [he] at bound ⊢
        rw [used,ite_eq_left rfl,mul_one]
        omega
      rw [used,ite_eq_right he]
      omega
    · have hm := Nat.mul_le_mul_left (W t) (show peak a d n p ≤ 1 by omega)
      rw [mul_one] at hm
      omega
  · have hm := hp (by omega)
    rw [ite_eq_right h,ite_eq_left (by omega : 2 ≤ peak a d n p),zero_add,
      used,ite_eq_right (by omega : peak a d n p ≠ 2)]
    refine bound.trans ?_
    have he : ∑ i ∈ range (n+1), W i * (i-t+(t-i)).factorization p = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have hi' := mem_range.mp hi
      by_cases hh : i=t
      · simp [hh]
      have hd : ¬p ∣ i-t+(t-i) := by
        intro hd
        have := Nat.le_of_dvd (by omega) hd
        omega
      rw [Nat.factorization_eq_zero_of_not_dvd hd,mul_zero]
    rw [he,add_zero]

private lemma mass_eq {a : ℕ} (ha : 0<a) (d n : ℕ) (W : ℕ → ℕ) :
    ∑ p ∈ (block a d n).primeFactors, (mass a d n W p:ℝ) * log p =
      ∑ i ∈ range (n+1), (W i:ℝ)*log (a+i*d:ℕ) := by
  simp only [mass,Nat.cast_sum,Nat.cast_mul,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hsum : ∑ p ∈ (block a d n).primeFactors, ((a+i*d).factorization p:ℝ)*log p =
      log (a+i*d:ℕ) := by
    rw [← prime_logs (show 0<a+i*d by omega)]
    symm
    refine sum_subset ?_ ?_
    · intro p hp
      obtain ⟨pp,dp,_⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primeFactors.mpr ⟨pp,dp.trans (dvd_prod_of_mem (fun i => a+i*d) hi),
        (block_pos ha d n).ne'⟩
    · intro p _ hp
      have h0 : (a+i*d).factorization p = 0 := by
        rwa [← Finsupp.notMem_support_iff,Nat.support_factorization]
      simp [h0]
  rw [← hsum,mul_sum]
  simp only [mul_assoc]

private lemma weighted_lower {H₀ : ℝ} {a d n N : ℕ} (ha : 0<a) (hc : a.Coprime d) (hN : n≤N)
    (hp : ∀ p∈(block a d n).primeFactors, N<p → 3≤peak a d n p)
    (W D : ℕ → ℕ) (hcert : Cert n N W D H₀) :
    ∑ i ∈ range (n+1), (W i:ℝ)*log (a+i*d:ℕ) ≤
      (∑ p ∈ (range (N+1)).filter Nat.Prime, (D p:ℝ)*log p) +
      ∑ p ∈ active a d n, (W (idx a d n p):ℝ)*load' a d n p := by
  let P := (block a d n).primeFactors
  rw [← mass_eq ha d n W]
  calc
    _ ≤ ∑ p ∈ P, ((if p≤N then (D p:ℝ)*log p else 0) +
        (if 2≤peak a d n p then (W (idx a d n p):ℝ)*load' a d n p else 0)) := by
      refine sum_le_sum fun p hm => ?_
      have h := mul_le_mul_of_nonneg_right
        ((Nat.cast_le (α:=ℝ)).mpr
          (mass_le ha hc hN (hp p hm) (Nat.mem_primeFactors.mp hm).1 W D hcert))
        (log_nat_nonneg p)
      simpa only [Nat.cast_add,Nat.cast_ite,Nat.cast_mul,Nat.cast_zero,
        add_mul,ite_mul,zero_mul,mul_assoc,load',used,Nat.cast_one] using h
    _ = (∑ p ∈ P.filter (fun p => p≤N), (D p:ℝ)*log p) +
        ∑ p ∈ active a d n, (W (idx a d n p):ℝ)*load' a d n p := by
      rw [sum_add_distrib, sum_filter, active, sum_filter]
    _ ≤ _ := by
      refine add_le_add (sum_le_sum_of_subset_of_nonneg ?_ ?_) le_rfl
      · intro p hm
        obtain ⟨h1,h2⟩ := mem_filter.mp hm
        exact mem_filter.mpr ⟨mem_range.mpr (by omega),(Nat.mem_primeFactors.mp h1).1⟩
      · exact fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (log_nat_nonneg p)

theorem price_lower {H₀ : ℝ} {a d n N : ℕ} (ha : 0<a) (hc : a.Coprime d) (hn : 9≤n)
    (hN : n≤N) (hH : H₀ ≤ log (a+n*d:ℕ))
    (hp : ∀ p∈(block a d n).primeFactors, N<p → 3≤peak a d n p)
    (W D : ℕ → ℕ) (hcert : Cert n N W D H₀) :
    (2*√(n:ℝ)-2/3)*(log (a+n*d:ℕ)-0.77+(a:ℝ)/(a+n*d:ℕ)) ≤
      ∑ p ∈ active a d n, (W (idx a d n p):ℝ)/1000*load' a d n p := by
  have hm : 0 < ((a+n*d:ℕ):ℝ) := by positivity
  have h1 := hcert.2.2 (log (a+n*d:ℕ))
    hH
    ((a:ℝ)/(a+n*d:ℕ)) (by positivity)
    ((div_le_one hm).mpr (Nat.cast_le.mpr (by omega)))
  have h2 : (∑ i ∈ range n, (W (i+1):ℝ) *
      (log (a+n*d:ℕ) - (1-(a:ℝ)/(a+n*d:ℕ))*(log n-log (i+1:ℕ)))) ≤
      ∑ i ∈ range (n+1), (W i:ℝ)*log (a+i*d:ℕ) := by
    rw [sum_range_succ']
    refine le_add_of_le_of_nonneg (sum_le_sum ?_) (mul_nonneg (Nat.cast_nonneg _) (log_nat_nonneg _))
    exact fun i _ => mul_le_mul_of_nonneg_left
      (term_lower ha (by omega : 0<n) (Nat.succ_pos i)) (Nat.cast_nonneg _)
  have h3 := weighted_lower ha hc hN hp W D hcert
  have he : (∑ p ∈ active a d n, (W (idx a d n p):ℝ)/1000*load' a d n p) =
      (∑ p ∈ active a d n, (W (idx a d n p):ℝ)*load' a d n p)/1000 := by
    rw [div_eq_mul_inv,sum_mul]
    exact sum_congr rfl fun i _ => by ring
  rw [he]
  linarith only [h1,h2,h3]

#print axioms price_lower
end
end JSP546.OddSharp
