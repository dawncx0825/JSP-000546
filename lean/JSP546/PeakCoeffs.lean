import JSP546.Mass
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Choose

/-! Exact exponents modulo a putative power, with one position per prime. -/
namespace JSP546
open Nat Finset

def peakExp (n l p j i : ℕ) : ℕ :=
  if j=n+1 then 0 else if i=j then
    (l - ((j.factorial * (n-j).factorial).factorization p % l)) % l
  else (Nat.dist i j).factorization p % l

private theorem hit_mod {a d n m : ℕ} (hm : 1 < m) (h : d.Coprime m) (hn : m ≤ n) :
    ∃ i ≤ n, m ∣ a+i*d := by
  obtain ⟨v,_,hv⟩ := Nat.exists_mul_mod_eq_one_of_coprime h hm
  let t := m - a%m
  have ht : m ∣ a+t := by
    have l := Nat.mod_lt a (show 0 < m by omega)
    exact ⟨a/m+1,by rw [Nat.mul_add,Nat.mul_one]; dsimp [t]; have := Nat.mod_add_div a m; omega⟩
  refine ⟨(t*v)%m, (Nat.mod_lt _ (by omega : 0<m)).le.trans hn, ?_⟩
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_comm v d,
    ← Nat.mul_mod_mod, hv, Nat.mul_one, ← Nat.add_mod]
  exact Nat.dvd_iff_mod_eq_zero.mp ht

private theorem from_gap {a d i j m : ℕ} (hj : m ∣ a+j*d) (hg : m ∣ Nat.dist i j) :
    m ∣ a+i*d := by
  rcases le_total i j with h|h
  · rw [Nat.dist_eq_sub_of_le h] at hg
    have he : a+j*d = a+i*d + (j-i)*d := by rw [add_assoc, ← add_mul, Nat.add_sub_of_le h]
    rw [he] at hj
    exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hg _)).mpr hj
  · rw [Nat.dist_eq_sub_of_le_right h] at hg
    have he : a+i*d = a+j*d + (i-j)*d := by rw [add_assoc, ← add_mul, Nat.add_sub_of_le h]
    rw [he]
    exact dvd_add hj (dvd_mul_of_dvd_left hg _)

theorem peak_gap {a d n i j p : ℕ} (ha : 0 < a) (hc : a.Coprime d)
    (hp : p.Prime) (hd : ¬ p ∣ d) (hj : j ≤ n)
    (he : peak a d n p = (a+j*d).factorization p) (hi : i ≤ n) (hne : i ≠ j) :
    (a+i*d).factorization p = (Nat.dist i j).factorization p := by
  have hg : 0 < Nat.dist i j := by unfold Nat.dist; omega
  have hu : Nat.dist i j ≤ n := by unfold Nat.dist; omega
  apply le_antisymm
  · let e := (a+i*d).factorization p
    have div : p^e ∣ a+i*d := (hp.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
    have div' : p^e ∣ a+j*d := (hp.pow_dvd_iff_le_factorization (by omega)).mpr
      (he ▸ valuation_le_peak (a:=a) (d:=d) (p:=p) hi)
    apply (hp.pow_dvd_iff_le_factorization hg.ne').mp
    exact dvd_add (common_dvd_gap hc div div') (common_dvd_gap hc div' div)
  · let r := (Nat.dist i j).factorization p
    have div : p^r ∣ Nat.dist i j := (hp.pow_dvd_iff_le_factorization hg.ne').mpr le_rfl
    have hu' := (Nat.le_of_dvd hg div).trans hu
    by_cases h1 : 1 < p^r
    · have hco : d.Coprime (p^r) := (hp.coprime_iff_not_dvd.mpr hd).symm.pow_right _
      obtain ⟨k,hk,hk'⟩ := hit_mod (a:=a) h1 hco hu'
      have ht := ((hp.pow_dvd_iff_le_factorization (by omega : a+k*d ≠ 0)).mp hk').trans
        (valuation_le_peak (n:=n) hk)
      rw [he] at ht
      apply (hp.pow_dvd_iff_le_factorization (by omega)).mp
      exact from_gap ((hp.pow_dvd_iff_le_factorization (by omega)).mpr ht) div
    · have h0 : r = 0 := by
        by_contra! hr
        have hu := Nat.pow_le_pow_right hp.pos (show 1 ≤ r by omega)
        rw [pow_one] at hu
        have := hp.two_le
        omega
      exact h0.le.trans (Nat.zero_le _)

private theorem fac_eq (p n : ℕ) :
    ∑ i ∈ range n, (i+1).factorization p = (factorial n).factorization p := by
  rw [← Nat.factorization_prod_apply (g := fun i : ℕ => i+1)
    (fun _ _ => Nat.succ_ne_zero _), prod_range_add_one_eq_factorial]

theorem peak_sum {a d n j p : ℕ} (ha : 0 < a) (hc : a.Coprime d)
    (hp : p.Prime) (hd : ¬p ∣ d) (hj : j ≤ n)
    (he : peak a d n p = (a+j*d).factorization p) :
    (block a d n).factorization p = (a+j*d).factorization p +
      (j.factorial * (n-j).factorial).factorization p := by
  let v := fun i : ℕ => (a+i*d).factorization p
  have left : ∑ i ∈ range j, v i = (factorial j).factorization p := by
    rw [← sum_range_reflect v, ← fac_eq]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    dsimp only [v]
    rw [peak_gap ha hc hp hd hj he (by omega) (by omega),
      Nat.dist_eq_sub_of_le (by omega), show j-(j-1-i) = i+1 by omega]
  have right : ∑ i ∈ range (n-j), v (j+(i+1)) = (factorial (n-j)).factorization p := by
    rw [← fac_eq]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    dsimp only [v]
    rw [peak_gap ha hc hp hd hj he (by omega) (by omega),
      Nat.dist_eq_sub_of_le_right (by omega), Nat.add_sub_cancel_left]
  unfold block
  rw [Nat.factorization_prod_apply (fun i _ => by omega)]
  change ∑ i ∈ range (n+1), v i = _
  rw [show n+1 = j+((n-j)+1) by omega, sum_range_add, sum_range_succ', Nat.add_zero, left,
    right, Nat.factorization_mul (factorial_pos j).ne' (factorial_pos (n-j)).ne', Finsupp.add_apply]
  dsimp only [v]
  omega

private theorem neg_residue {x y l : ℕ} (hl : 2≤l) (he : (x+y)%l=0) :
    x%l = (l - y%l)%l := by
  have hx := Nat.mod_lt x (by omega : 0 < l)
  have hy := Nat.mod_lt y (by omega : 0 < l)
  rw [Nat.add_mod] at he
  by_cases hs : x%l+y%l = 0
  · rw [show y%l=0 by omega, Nat.sub_zero, Nat.mod_self]
    omega
  have h := Nat.eq_of_dvd_of_lt_two_mul hs (Nat.dvd_iff_mod_eq_zero.mpr he) (by omega)
  rw [show l-y%l=x%l by omega, Nat.mod_mod]

private theorem choose_peak {a d n y l : ℕ} (ha : 0<a) (hc : a.Coprime d)
    (hl : 2≤l) (eq : block a d n = y^l) (p : ℕ) :
    ∃ j ≤ n+1, p.Prime → ∀ i ≤ n, (a+i*d).factorization p % l = peakExp n l p j i := by
  by_cases hd : p ∣ d
  · refine ⟨n+1,le_rfl,fun hp i _ => ?_⟩
    have hn := (hp.coprime_iff_not_dvd.mp
      (((Nat.coprime_add_mul_right_left a d i).mpr hc).symm.of_dvd_left hd))
    simp [peakExp,Nat.factorization_eq_zero_of_not_dvd hn]
  obtain ⟨j,hj,he⟩ := peak_witness a d n p
  refine ⟨j,by omega,fun hp i hi => ?_⟩
  rw [peakExp,ite_eq_right (by omega : j ≠ n+1)]
  by_cases h : i=j
  · subst i
    rw [ite_eq_left rfl]
    apply neg_residue hl
    rw [← peak_sum ha hc hp hd hj he,eq,Nat.factorization_pow,
      Finsupp.smul_apply,smul_eq_mul,Nat.mul_mod_right]
  rw [ite_eq_right h,peak_gap ha hc hp hd hj he hi h]

private theorem large_val {a d n i y l p : ℕ} (ha : 0<a) (hc : a.Coprime d)
    (eq : block a d n = y^l) (hi : i ≤ n) (hp : p ∈ (a+i*d).primeFactors)
    (hn : n < p) : (a+i*d).factorization p % l = 0 := by
  have dv := (mem_primeFactors.mp hp).2.1
  have he : (block a d n).factorization p = (a+i*d).factorization p := by
    unfold block
    rw [Nat.factorization_prod_apply (fun j _ => by omega)]
    apply sum_eq_single_of_mem i (mem_range.mpr (by omega))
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

private theorem separate {X n l : ℕ} (hX : 0 < X)
    (h : ∀ p ∈ X.primeFactors, n < p → X.factorization p % l = 0) :
    ∃ x, X = (∏ p ∈ (range (n+1)).filter Nat.Prime, p^(X.factorization p % l))*x^l := by
  let S := ((range (n+1)).filter Nat.Prime) ∪ X.primeFactors
  let f := fun p : ℕ => X.factorization p
  have hprod : X = ∏ p ∈ S, p^(f p) := by
    refine (Nat.prod_factorization_pow_eq_self hX.ne').symm.trans ?_
    refine Finset.prod_subset subset_union_right ?_
    intro p _ hm
    have hz : X.factorization p = 0 := by
      rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
    simp [hz]
  have hres : (∏ p ∈ (range (n+1)).filter Nat.Prime, p^(f p % l)) = ∏ p ∈ S, p^(f p % l) := by
    refine Finset.prod_subset subset_union_left ?_
    intro p hp hm
    have hp' := (mem_union.mp hp).resolve_left hm
    have hkp : n < p := by
      by_contra! hs
      exact hm (mem_filter.mpr ⟨mem_range.mpr (by omega),(mem_primeFactors.mp hp').1⟩)
    rw [show f p % l = 0 from h p hp' hkp, pow_zero]
  refine ⟨∏ p ∈ S, p^(f p/l),hprod.trans ?_⟩
  rw [hres,← Finset.prod_pow, ← prod_mul_distrib]
  refine prod_congr rfl (fun p _ => ?_)
  rw [← pow_mul, ← pow_add, mul_comm (f p/l), Nat.mod_add_div]

theorem peak_coeffs {a d n y l : ℕ} (ha : 0<a) (_hd : 0<d)
    (hc : a.Coprime d) (hl : 2≤l) (eq : block a d n = y^l) :
    ∃ J x : ℕ → ℕ, (∀ p, J p ≤ n+1) ∧ ∀ i ≤ n, a+i*d =
      (∏ p ∈ (range (n+1)).filter Nat.Prime, p^(peakExp n l p (J p) i))*(x i)^l := by
  choose J hJ hj using (choose_peak ha hc hl eq)
  have h (i : ℕ) : ∃ x : ℕ, i ≤ n → a+i*d =
      (∏ p ∈ (range (n+1)).filter Nat.Prime, p^(peakExp n l p (J p) i))*x^l := by
    by_cases hi : i ≤ n
    · obtain ⟨x,hx⟩ := separate (show 0<a+i*d by omega) (fun _ => large_val ha hc eq hi)
      refine ⟨x,fun _ => hx.trans ?_⟩
      congr 1
      exact prod_congr rfl fun p hp => congrArg (p^·) (hj p (mem_filter.mp hp).2 i hi)
    exact ⟨1,fun h => (hi h).elim⟩
  choose x hx using h
  exact ⟨J,x,hJ,hx⟩

#print axioms peak_gap
#print axioms peak_sum
#print axioms peak_coeffs
end JSP546
