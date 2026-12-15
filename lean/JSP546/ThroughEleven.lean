import JSP546.ThroughSeven
import JSP546.EightTen
import JSP546.Eleven
import JSP546.Eight
import JSP546.PairDescent
import JSP546.LastCube

namespace JSP546
open Finset

theorem through_eleven {a d k y l : ℕ} (ha : 0 < a) (hd : 0 < d) (hc : a.Coprime d)
    (hk : 4 ≤ k) (hk' : k ≤ 11) (hl : 2 ∣ l) :
    ∏ i ∈ range k, (a+i*d) ≠ y^l := by
  by_cases h : k ≤ 7
  · exact even_small ha hd hc hk h hl
  obtain ⟨m,rfl⟩ := hl
  rw [Nat.mul_comm 2 m, pow_mul]
  have h8 : 8 ≤ k := by omega
  interval_cases k
  · exact eight_square ha hd hc no_105
  · exact nine_square ha hd hc PairTest.no_15
  · exact ten_square ha hd hc PairTest.no_15
  · exact eleven_square ha hd hc PairTest.no_10

theorem residual {a d k y l : ℕ} (ha : 0 < a) (hd : 0 < d) (hc : a.Coprime d)
    (hk : 4 ≤ k) (hl : 2 ≤ l) (he : ∏ i ∈ range k, (a+i*d) = y^l) :
    (12 ≤ k ∧ k ≤ 100 ∧ ∃ z : ℕ, ∏ i ∈ range k, (a+i*d) = z^2) ∨
    (k=4 ∧ (cube_row a d 6 1 4 9 ∨ cube_row a d 9 4 1 6)) ∨
    (5 ≤ k ∧ k ≤ 34 ∧ ∃ p z : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ l ∧
       ∏ i ∈ range k, (a+i*d) = z^p) := by
  rcases short_reduction ha hd hc hk hl he with ⟨_,h,z,hz⟩|⟨rfl,z,hz⟩|hr
  · have h12 : 12 ≤ k := by
      by_contra! h'
      exact through_eleven ha hd hc hk (by omega) (by decide : 2 ∣ 2) hz
    exact Or.inl ⟨h12,h,z,hz⟩
  · exact Or.inr (Or.inl ⟨rfl,last_cube ha hd hc hz⟩)
  · exact Or.inr (Or.inr hr)

#print axioms through_eleven
#print axioms residual
end JSP546
