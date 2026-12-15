import JSP546.Mass
import JSP546.FiveSquare
import Mathlib.Tactic.Choose

namespace JSP546
open Nat Finset

private theorem residual_coeff {k X : ℕ} (hX : 0 < X)
    (h : ∀ p ∈ X.primeFactors, k ≤ p → X.factorization p % 2 = 0) :
    ∃ c x, c ∣ (∏ p ∈ (range k).filter Nat.Prime, p) ∧ X = c*x^2 := by
  let S := ((range k).filter Nat.Prime) ∪ X.primeFactors
  let f := fun p : ℕ => X.factorization p
  have hprod : X = ∏ p ∈ S, p^(f p) := by
    refine (Nat.prod_factorization_pow_eq_self hX.ne').symm.trans ?_
    refine Finset.prod_subset subset_union_right ?_
    intro p _ hm
    have hz : X.factorization p = 0 := by
      rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
    simp [hz]
  have hres : (∏ p ∈ ((range k).filter Nat.Prime), p^(f p % 2)) = ∏ p ∈ S, p^(f p % 2) := by
    refine Finset.prod_subset subset_union_left ?_
    intro p hp hm
    have hp' := (mem_union.mp hp).resolve_left hm
    have hkp : k ≤ p := by
      by_contra! hs
      exact hm (mem_filter.mpr ⟨mem_range.mpr hs,(mem_primeFactors.mp hp').1⟩)
    rw [show f p % 2 = 0 from h p hp' hkp, pow_zero]
  refine ⟨∏ p ∈ S, p^(f p%2),∏ p ∈ S, p^(f p/2),?_,hprod.trans ?_⟩
  · rw [← hres]
    refine prod_dvd_prod_of_dvd _ _ (fun p _ => ?_)
    exact (pow_dvd_pow p (show f p%2 ≤ 1 by omega)).trans (by rw [pow_one])
  rw [← Finset.prod_pow, ← prod_mul_distrib]
  refine prod_congr rfl (fun p _ => ?_)
  rw [← pow_mul, ← pow_add, mul_comm (f p/2), Nat.mod_add_div]

private theorem residual_term {a d y k i : ℕ} (ha : 0<a) (hc : a.Coprime d)
    (eq : ∏ j ∈ range k, (a+j*d) = y^2) (hi : i<k) :
    ∃ c x, c ∣ (∏ p ∈ (range (max i (k-1-i)+1)).filter Nat.Prime, p) ∧ a+i*d = c*x^2 := by
  apply residual_coeff (by omega)
  intro p hp hkp
  obtain ⟨_,dv,_⟩ := mem_primeFactors.mp hp
  have he : (∏ j ∈ range k, (a+j*d)).factorization p = (a+i*d).factorization p := by
    rw [Nat.factorization_prod_apply (fun j _ => by omega)]
    apply sum_eq_single_of_mem i (mem_range.mpr hi)
    intro j hj hne
    have hj' := mem_range.mp hj
    apply Nat.factorization_eq_zero_of_not_dvd
    intro dj
    rcases lt_or_gt_of_ne hne with h|h
    · have := Nat.le_of_dvd (show 0 < i-j by omega) (common_dvd_gap hc dv dj)
      omega
    · have := Nat.le_of_dvd (show 0 < j-i by omega) (common_dvd_gap hc dj dv)
      omega
  rw [← he,eq,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Nat.mul_mod_right]

private theorem coeff_total {a d y k : ℕ} (ha : 0<a)
    (eq : ∏ j ∈ range k, (a+j*d) = y^2) {c x : ℕ → ℕ}
    (hh : ∀ i < k, c i ∣ (∏ p ∈ (range (max i (k-1-i)+1)).filter Nat.Prime, p) ∧ a+i*d = c i*(x i)^2) :
    ∃ z : ℕ, ∏ i ∈ range k, c i = z^2 := by
  have he : (∏ i ∈ range k, x i)^2 * (∏ i ∈ range k, c i) = y^2 := by
    rw [← eq, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact prod_congr rfl (fun i hi => by rw [mul_comm]; exact (hh i (mem_range.mp hi)).2.symm)
  apply Five.remaining (x:=(∏ i ∈ range k, x i)^2) _ rfl he
  apply Nat.pow_pos
  refine Finset.prod_pos (fun i hi => ?_)
  have h := (hh i (mem_range.mp hi)).2
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz,zero_pow (by decide),mul_zero] at h
  omega

theorem tight_square_coeffs {a d y k : ℕ} (ha : 0<a) (hd : 0<d)
    (hc : a.Coprime d) (hk : 4≤k) (eq : ∏ i ∈ range k, (a+i*d) = y^2) :
    ∃ c x : ℕ → ℕ, (∀ i < k, c i ∣ (∏ p ∈ (range (max i (k-1-i)+1)).filter Nat.Prime, p) ∧ a+i*d = c i*(x i)^2) ∧
      (∃ z : ℕ, ∏ i ∈ range k, c i = z^2) ∧ ¬ (c 0=1 ∧ c 1=1 ∧ c 2=1 ∧ c 3=1) := by
  have h (i : ℕ) : ∃ c x : ℕ, i < k → c ∣ (∏ p ∈ (range (max i (k-1-i)+1)).filter Nat.Prime, p) ∧ a+i*d = c*x^2 := by
    by_cases hi : i < k
    · obtain ⟨c,x,h⟩ := residual_term ha hc eq hi
      exact ⟨c,x,fun _ => h⟩
    exact ⟨1,1,fun h => (hi h).elim⟩
  choose c x hh using h
  refine ⟨c,x,hh,coeff_total ha eq hh,?_⟩
  rintro ⟨h0,h1,h2,h3⟩
  apply four_square a d (∏ i ∈ range 4, x i) ha hd hc
  rw [← Finset.prod_pow]
  refine prod_congr rfl (fun i hi => ?_)
  have hi' := mem_range.mp hi
  rw [(hh i (by omega)).2]
  have he : c i = 1 := by interval_cases i <;> assumption
  rw [he,one_mul]

#print axioms tight_square_coeffs
end JSP546
