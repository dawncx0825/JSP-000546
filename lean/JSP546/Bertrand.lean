import JSP546.Double
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Int.GCD

open Finset Nat
namespace JSP546

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 3000 in
private theorem pi_small :
    ∀ r : Fin 67, 34 ≤ r.val → 3 * Nat.count Nat.Prime (r.val+1) ≤ r.val := by
  decide +kernel

theorem pi_single (n : ℕ) (hn : 34 ≤ n) :
    3 * ((range (n+1)).filter Nat.Prime).card ≤ n := by
  rw [← Nat.count_eq_card_filter_range]
  by_cases h : n < 67
  · exact pi_small ⟨n,h⟩ hn
  have H := pi_three ((n+1)/2) (by omega)
  rw [← Nat.count_eq_card_filter_range] at H
  have hm := Nat.count_monotone Nat.Prime (show n+1 ≤ 2*((n+1)/2)+1 by omega)
  omega

theorem prime_of_height {a d n : ℕ} (ha : 0 < a) (hc : a.Coprime d)
    (hn : 34 ≤ n) (hM : n^3 < (a+n*d)^2) :
    ∃ p ∈ (block a d n).primeFactors, n < p := by
  by_contra! he
  let H := Real.log (a+n*d : ℕ)
  have nh : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h3 : 3*Real.log n < 2*H := by
    have hh := Real.log_lt_log (pow_pos nh 3)
      (show (n:ℝ)^3 < (↑(a+n*d : ℕ) : ℝ)^2 by exact_mod_cast hM)
    simpa only [Real.log_pow, Nat.cast_ofNat] using hh
  have Hpos : 0 < H := by
    have Lpos := Real.log_pos (show 1 < (n:ℝ) by exact_mod_cast (show 1 < n by omega))
    linarith
  have subs : (block a d n).primeFactors ⊆ (range (n+1)).filter Nat.Prime :=
    fun p hp => mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (he p hp)),(mem_primeFactors.mp hp).1⟩
  have ub : (n:ℝ)*(H-Real.log n) ≤ (((range (n+1)).filter Nat.Prime).card:ℝ)*H := by
    refine (peak_mass ha hc (by omega : 0 < n)).trans ?_
    calc
      _ ≤ ∑ _p ∈ (block a d n).primeFactors, H :=
        sum_le_sum fun p hp => peak_le_height ha (mem_primeFactors.mp hp).1
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card subs)) Hpos.le
  have hpi : 3*(((range (n+1)).filter Nat.Prime).card:ℝ) ≤ n := by
    exact_mod_cast pi_single n hn
  linarith only [mul_le_mul_of_nonneg_right hpi Hpos.le, ub, mul_lt_mul_of_pos_left h3 nh]


theorem single_factorization {a n p : ℕ} (ha : 0 < a) (hp : p.Prime)
    (lo : a ≤ p) (hi : p ≤ a+n) (lt : a+n < 2*p) :
    (block a 1 n).factorization p = 1 := by
  unfold block
  simp only [mul_one]
  rw [Nat.factorization_prod_apply (fun i _ => by omega), sum_eq_single (p-a)]
  · rw [Nat.add_sub_of_le lo, hp.factorization_self]
  · intro i hi' hne
    have hi'' := mem_range.mp hi'
    apply Nat.factorization_eq_zero_of_not_dvd
    intro dv
    have he := Nat.eq_of_dvd_of_lt_two_mul (by omega) dv (by omega)
    omega
  · intro h
    exact (h (mem_range.mpr (by omega))).elim

theorem single_factorial {n p : ℕ} (hp : p.Prime) (hi : p ≤ n) (lt : n < 2*p) :
    (factorial n).factorization p = 1 := by
  have lo := hp.one_le
  have h := single_factorization (a:=1) (n:=n-1) (by decide) hp lo (by omega) (by omega)
  unfold block at h
  simp only [show n-1+1 = n by omega, mul_one, add_comm 1, prod_range_add_one_eq_factorial] at h
  exact h

theorem consecutive_small {a n y l : ℕ} (ha : 0 < a) (hn : 1 ≤ n)
    (hle : a ≤ n+1) (hl : 2 ≤ l) : block a 1 n ≠ y^l := by
  intro eq
  obtain ⟨p,hp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul ((a+n)/2) (by omega)
  have h := single_factorization (a:=a) (n:=n) ha hp (by omega) (by omega) (by omega)
  rw [eq, factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h
  have ht := Nat.le_of_dvd (show 0 < 1 by decide) (show l ∣ 1 from ⟨_,h.symm⟩)
  omega

theorem small_prime_dvd {a d n p : ℕ} (hp : p.Prime) (hn : p ≤ n) (hd : ¬ p ∣ d) :
    p ∣ block a d n := by
  obtain ⟨m,_,hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    (hp.coprime_iff_not_dvd.mpr hd).symm hp.one_lt
  let t := p - a%p
  have htp : p ∣ a+t := by
    have l := Nat.mod_lt a hp.pos
    exact ⟨a/p+1,by rw [Nat.mul_add, Nat.mul_one]; dsimp [t]; have := Nat.mod_add_div a p; omega⟩
  refine dvd_trans ?_ (dvd_prod_of_mem (fun i => a+i*d)
    (mem_range.mpr (show (t*m)%p < n+1 by have := Nat.mod_lt (t*m) hp.pos; omega)))
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_comm m d,
    ← Nat.mul_mod_mod, hm, Nat.mul_one, ← Nat.add_mod]
  exact Nat.dvd_iff_mod_eq_zero.mp htp

theorem height_lower_of_three {a d n y l : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hc : a.Coprime d) (hn : 2 ≤ n) (hl : 3 ≤ l) (eq : block a d n = y^l) :
    n^2 < 4*(a+n*d) := by
  obtain ⟨p,hp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (n/2) (by omega)
  have hp1 : p ≤ n := by omega
  have hp2 : n < 2*p := by omega
  have hm : p^2 ≤ a+n*d := by
    by_cases hpd : p ∣ d
    · rw [sq]
      exact (Nat.mul_le_mul hp1 (Nat.le_of_dvd hd hpd)).trans (Nat.le_add_left _ _)
    have dv : p ∣ block a d n := small_prime_dvd hp hp1 hpd
    have ub := product_factorization_le (n:=n) ha hc hp
    rw [single_factorial hp hp1 hp2] at ub
    have pos := hp.factorization_pos_of_dvd (block_pos ha d n).ne' dv
    change (block a d n).factorization p ≤ _ at ub
    rw [eq, factorization_pow, Finsupp.smul_apply, smul_eq_mul] at pos ub
    have h := le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left pos)) ub
    obtain ⟨i,hi,hei⟩ := peak_witness a d n p
    have hpos : 0 < a+i*d := by omega
    exact le_trans (Nat.le_of_dvd hpos ((hp.pow_dvd_iff_le_factorization hpos.ne').mpr
      (by omega))) (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)
  nlinarith [Nat.pow_lt_pow_left hp2 (by decide : (2:ℕ) ≠ 0)]

theorem prime_of_three {a d n y l : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hc : a.Coprime d) (hn : 34 ≤ n) (hl : 3 ≤ l) (eq : block a d n = y^l) :
    ∃ p ∈ (block a d n).primeFactors, n < p := by
  apply prime_of_height ha hc hn
  have h := height_lower_of_three ha hd hc (by omega) hl eq
  have h1 := Nat.pow_lt_pow_left h (by decide : (2:ℕ) ≠ 0)
  have h2 := Nat.mul_lt_mul_of_pos_right (show 16 < n by omega) (show 0 < n^3 by positivity)
  nlinarith only [h1,h2]

theorem double_height_of_three {a d n y l : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hc : a.Coprime d) (hn : 34 ≤ n) (hl : 3 ≤ l) (eq : block a d n = y^l) :
    (l:ℝ) * Real.log (2*(n:ℝ)) ≤ Real.log (a+n*d : ℕ) := by
  obtain ⟨p,hp,hnp⟩ := prime_of_three ha hd hc hn hl eq
  exact double_height ha hc (Or.inl ⟨hl,hn⟩) eq hp hnp

#print axioms pi_single
#print axioms prime_of_height
#print axioms consecutive_small
#print axioms double_height_of_three
end JSP546
