import JSP546.Gain
import JSP546.Arch
import JSP546.Transfer
import JSP546.Bertrand

/-! The long-progression argument, using the formalized spectral inequality. -/
namespace JSP546
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open Finset Real

theorem exclusion_of_double_height {a d n y l : ℕ}
    (ha : 0 < a) (hd : 0 < d) (hc : a.Coprime d)
    (hl : (3 ≤ l ∧ 34 ≤ n) ∨ (2 ≤ l ∧ 100 ≤ n))
    (hH : (l:ℝ) * log (2*(n:ℝ)) ≤ log (a+n*d : ℕ)) : block a d n ≠ y^l := by
  intro eq
  have hn : 34 ≤ n := by omega
  have hn' : 0 < n := by omega
  have hs : 1 ≤ √(n:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn')
  let B : Band := ⟨1,4*√(n:ℝ),zero_lt_one,by linarith⟩
  have hw : B.width = 1-1/(4*√(n:ℝ)) := by simp [B,Band.width]
  have hL : 0 ≤ log (2*(n:ℝ)) := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ 2*n by omega))
  have h2 : 2 * log (2*(n:ℝ)) ≤ log (a+n*d : ℕ) :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 ≤ l by omega)) hL).trans hH
  have hW := active_weight ha hc hn eq (by omega) h2
  rw [← hw] at hW
  have upper := (active_spectral_limit ha hd hc hn' B hW (gain a d n B)
    (fun p _ => gain_eq a d n B p)).trans_lt (arch_upper ha hd hn rfl rfl)
  apply (not_le.mpr upper)
  rcases hl with ⟨h3,hn3⟩ | ⟨_,hn2⟩
  · apply gain_total (j:=3) (c:=0.44) ha hc eq rfl rfl (Or.inl ⟨rfl,rfl,hn3,h3⟩)
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h3) hL).trans hH
  · exact gain_total (j:=2) (c:=0.366) ha hc eq rfl rfl
      (Or.inr ⟨rfl,rfl,hn2,by omega⟩) h2

theorem long_of_prime {a d n y l p : ℕ}
    (ha : 0 < a) (hd : 0 < d) (hc : a.Coprime d)
    (hl : (3 ≤ l ∧ 34 ≤ n) ∨ (2 ≤ l ∧ 100 ≤ n))
    (hp : p ∈ (block a d n).primeFactors) (hnp : n < p) : block a d n ≠ y^l := by
  intro eq
  exact exclusion_of_double_height ha hd hc hl (double_height ha hc hl eq hp hnp) eq

theorem long_high {a d n y l : ℕ} (ha : 0 < a) (hd : 0 < d) (hc : a.Coprime d)
    (hl : (3 ≤ l ∧ 34 ≤ n) ∨ (2 ≤ l ∧ 100 ≤ n))
    (hM : n^3 < (a+n*d)^2) : block a d n ≠ y^l := by
  obtain ⟨p,hp,hnp⟩ := prime_of_height ha hc (by omega) hM
  exact long_of_prime ha hd hc hl hp hnp

theorem long_three {a d k y l : ℕ} (ha : 0 < a) (hd : 0 < d) (hc : a.Coprime d)
    (hk : 35 ≤ k) (hl : 3 ≤ l) : ∏ i ∈ range k, (a+i*d) ≠ y^l := by
  obtain _|n := k
  · omega
  intro eq
  change block a d n = y^l at eq
  have hh := double_height_of_three ha hd hc (by omega) hl eq
  exact exclusion_of_double_height ha hd hc (Or.inl ⟨hl,by omega⟩) hh eq

#print axioms exclusion_of_double_height
#print axioms long_high
#print axioms long_three
end JSP546
