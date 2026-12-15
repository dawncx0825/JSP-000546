import JSP546.SixSeven
import JSP546.SixDescent
import JSP546.FourHigh
import JSP546.Coverage

namespace JSP546
open Finset

theorem even_small {a d k y l : ℕ} (ha : 0 < a) (hd : 0 < d) (hc : a.Coprime d)
    (hk : 4 ≤ k) (hk' : k ≤ 7) (hl : 2 ∣ l) :
    ∏ i ∈ range k, (a+i*d) ≠ y^l := by
  obtain ⟨m,rfl⟩ := hl
  rw [Nat.mul_comm 2 m, pow_mul]
  interval_cases k
  · exact four_square a d _ ha hd hc
  · exact five_square ha hd hc
  · exact six_square ha hd hc no_six
  · exact seven_square ha hd hc no_six

theorem short_reduction {a d k y l : ℕ} (ha : 0 < a) (hd : 0 < d) (hc : a.Coprime d)
    (hk : 4 ≤ k) (hl : 2 ≤ l) (he : ∏ i ∈ range k, (a+i*d) = y^l) :
    (8 ≤ k ∧ k ≤ 100 ∧ ∃ z : ℕ, ∏ i ∈ range k, (a+i*d) = z^2) ∨
    (k = 4 ∧ ∃ z : ℕ, ∏ i ∈ range k, (a+i*d) = z^3) ∨
    (5 ≤ k ∧ k ≤ 34 ∧ ∃ p z : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ l ∧
       ∏ i ∈ range k, (a+i*d) = z^p) := by
  rcases remaining_cases ha hd hc hk hl he with ⟨heven,_,h100,_,hz⟩ | ⟨_,h34,_,p,z,hp,h3,hpl,hz⟩
  · have h8 : 8 ≤ k := by
      by_contra! h
      exact even_small ha hd hc hk (by omega) heven he
    exact Or.inl ⟨h8,h100,hz⟩
  by_cases h4 : k = 4
  · subst k
    have hne : p ≠ 4 := by intro h; rw [h] at hp; exact (by decide : ¬ (4:ℕ).Prime) hp
    by_cases h : p = 3
    · subst p
      exact Or.inr (Or.inl ⟨rfl,z,hz⟩)
    exact (four_high_prime ha hd hc (by omega) hp hz).elim
  · exact Or.inr (Or.inr ⟨by omega,h34,p,z,hp,h3,hpl,hz⟩)

#print axioms even_small
#print axioms short_reduction
end JSP546
