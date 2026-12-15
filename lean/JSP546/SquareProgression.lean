import JSP546.Bertrand
import JSP546.SquareDivisibility
import JSP546.LcmBound
import JSP546.SquareNumeric
import Mathlib.Data.Nat.GCD.BigOperators

namespace JSP546
open Nat Finset

theorem two_step_small {a n y : ℕ} (ha : 0 < a) (hc : a.Coprime 2) (hn : 2 ≤ n)
    (hs : a+ n*2 < 4*n) : block a 2 n ≠ y^2 := by
  intro eq
  obtain ⟨p,hp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul ((a+n*2)/2) (by omega)
  obtain ⟨u,hu⟩ := hc.odd_of_right
  obtain ⟨v,hv⟩ := hp.odd_of_ne_two (by omega)
  have h : (block a 2 n).factorization p = 1 := by
    unfold block
    rw [Nat.factorization_prod_apply (fun i _ => by omega), sum_eq_single (v-u)]
    · rw [show a+(v-u)*2 = p by omega,hp.factorization_self]
    · intro i hi' hne
      have hi'' := mem_range.mp hi'
      apply Nat.factorization_eq_zero_of_not_dvd
      intro dv
      have he := Nat.eq_of_dvd_of_lt_two_mul (by omega) dv (by omega)
      omega
    · intro h
      exact (h (mem_range.mpr (by omega))).elim
  rw [eq, factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h
  omega

private theorem factorial_three (n : ℕ) : 3^(n/6) ∣ (n/2)! := by
  apply (Nat.prime_three.pow_dvd_iff_le_factorization (factorial_pos _).ne').mpr
  rw [Nat.factorization_factorial Nat.prime_three (show Nat.log 3 (n/2) < Nat.log 3 (n/2)+2 by omega)]
  have h := Finset.single_le_sum (f:=fun i => n/2 / (3:ℕ)^i) (fun _ _ => Nat.zero_le _)
    (show 1 ∈ Ico 1 (Nat.log 3 (n/2)+2) from mem_Ico.mpr ⟨by omega, by omega⟩)
  rw [pow_one, Nat.div_div_eq_div_mul] at h
  exact h

private theorem coprime_root {a d n y : ℕ} (hc : a.Coprime d) (eq : block a d n = y^2) :
    d.Coprime y := by
  apply Nat.Coprime.of_dvd_right (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0))
  rw [← eq]
  exact Nat.coprime_prod_right_iff.mpr fun i _ => ((Nat.coprime_add_mul_right_left a d i).mpr hc).symm

theorem square_weighted {a d n y S : ℕ} (ha : 0 < a) (hc : a.Coprime d) (hn : 0 < n)
    (eq : block a d n = y^2) (hs : S ∣ (n/2)!) (hy : S.Coprime y) :
    S^2 * block a d n ≤ n ! * (n*2^n*(4^(Nat.sqrt (a+n*d)))^2) := by
  let m := (n/2)!
  let t := Nat.sqrt (a+n*d)
  let L := lcmUpto t
  have hm : 0 < m := factorial_pos _
  obtain ⟨D,hd,hD⟩ := half_factorial hn
  change n ! = m^2*D at hD
  have hpos : 0 < m^2*D := hD ▸ factorial_pos n
  have hdpos := Nat.pos_of_mul_pos_left hpos
  have hdiv := square_dvd_lcm ha hc eq
  change y*m ∣ n ! * L at hdiv
  rw [hD, sq, mul_assoc, mul_assoc, mul_comm y] at hdiv
  have dy : y ∣ m*(D*L) := Nat.dvd_of_mul_dvd_mul_left hm hdiv
  have ds : S ∣ m*(D*L) := dvd_mul_of_dvd_left hs _
  have he := Nat.le_of_dvd (Nat.mul_pos hm (Nat.mul_pos hdpos (lcmUpto_pos t)))
    (hy.mul_dvd_of_dvd_of_dvd ds dy)
  rw [eq, ← mul_pow]
  calc
    _ ≤ (m*(D*L))^2 := Nat.pow_le_pow_left he 2
    _ = n ! * (D*L^2) := by rw [hD]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul hd
      (Nat.pow_le_pow_left (lcmUpto_le_four_pow t) 2))

private theorem upper_contradiction {a d n y S k : ℕ} (ha : 0 < a) (hc : a.Coprime d)
    (hn : 0 < n) (eq : block a d n = y^2) (hs : S ∣ (n/2)!) (hy : S.Coprime y)
    (hlo : k^n * n ! ≤ S^2 * block a d n)
    (hhi : n*2^n*(4^(Nat.sqrt (a+n*d)))^2 < k^n) : False := by
  have h := hlo.trans (square_weighted ha hc hn eq hs hy)
  rw [mul_comm (k^n)] at h
  exact (not_lt_of_ge h) (Nat.mul_lt_mul_of_pos_left hhi (factorial_pos _))

private theorem lower_block {a d n k : ℕ} (ha : 0 < a) (hn : 0 < n)
    (hk : k*n ≤ a+n*d) : k^n * n ! ≤ block a d n := by
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < n^n by positivity)
  calc
    _ = n ! * (k*n)^n := by rw [mul_pow]; ring
    _ ≤ n ! * (a+n*d)^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk _)
    _ ≤ _ := product_bound ha d n

theorem square_progression_height {a d n y : ℕ} (ha : 0 < a) (hd : 2 ≤ d)
    (hc : a.Coprime d) (hn : 100 ≤ n) (eq : block a d n = y^2) :
    n^3 < (a+n*d)^2 := by
  by_contra! hM
  have hn' : 0 < n := by omega
  have elim (k : ℕ) (hk : k*n ≤ a+n*d)
      (ht : n*2^n*(4^(Nat.sqrt (a+n*d)))^2 < k^n) : False := by
    apply upper_contradiction ha hc hn' eq (one_dvd _) (Nat.coprime_one_left y) _ ht
    simpa using lower_block ha hn' hk
  by_cases h6 : 6*n ≤ a+n*d
  · exact elim 6 h6 (envelope_six hn hM)
  by_cases h5 : 5*n ≤ a+n*d
  · exact elim 5 h5 (envelope_five hn (by omega))
  have ht := envelope_four hn (show a+n*d < 5*n by omega)
  by_cases h4 : 4*n ≤ a+n*d
  · exact elim 4 h4 ht
  have hd' : d < 4 := by
    by_contra! h
    have := Nat.mul_le_mul_left n h
    omega
  rcases (show d = 2 ∨ d = 3 by omega) with rfl|rfl
  · exact two_step_small ha hc (by omega) (by omega) eq
  have hy := (coprime_root hc eq).pow_left (n/6)
  apply upper_contradiction ha hc hn' eq (factorial_three n) hy _ ht
  calc
    _ ≤ ((3^(n/6))^2 * 3^n) * n ! := Nat.mul_le_mul_right _ (three_boost hn)
    _ ≤ _ := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (lower_block ha hn' (by omega))

theorem square_double_height {a d n y : ℕ} (ha : 0 < a) (hd : 2 ≤ d)
    (hc : a.Coprime d) (hn : 100 ≤ n) (eq : block a d n = y^2) :
    (2:ℝ)*Real.log (2*(n:ℝ)) ≤ Real.log (a+n*d : ℕ) := by
  obtain ⟨p,hp,hp'⟩ := prime_of_height ha hc (by omega) (square_progression_height ha hd hc hn eq)
  simpa using double_height ha hc (Or.inr ⟨le_rfl,hn⟩) eq hp hp'

#print axioms two_step_small
#print axioms square_progression_height
#print axioms square_double_height
end JSP546
