import JSP546.Large
import JSP546.FiveSquare
import JSP546.FourCubic

namespace JSP546
open Finset

/-- A reduction to the remaining square and odd-prime cases. -/
theorem remaining_cases {a d k y l : ℕ} (ha : 0 < a) (hd : 0 < d) (hc : a.Coprime d)
    (hk : 4 ≤ k) (hl : 2 ≤ l) (he : ∏ i ∈ range k, (a+i*d) = y^l) :
    (2 ∣ l ∧ 6 ≤ k ∧ k ≤ 100 ∧ (35 ≤ k → l = 2) ∧
      ∃ z : ℕ, ∏ i ∈ range k, (a+i*d) = z^2) ∨
      (4 ≤ k ∧ k ≤ 34 ∧ ¬2 ∣ l ∧
        ∃ p z : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ l ∧ ∏ i ∈ range k, (a+i*d) = z^p) := by
  have h100 : k ≤ 100 := by
    by_contra! h
    exact erdos672_large ha hd hc (by omega) hl he
  by_cases h : 2 ∣ l
  · have h6 : 6 ≤ k := by
      by_contra! hm
      rcases (show k = 4 ∨ k = 5 by omega) with rfl|rfl
      · exact four_even a d y l ha hd hc h he
      · exact five_even ha hd hc h he
    refine Or.inl ⟨h,h6,h100,?_,?_⟩
    · intro h35
      by_contra h2
      exact long_three ha hd hc h35 (by omega) he
    · obtain ⟨m,hm⟩ := h
      exact ⟨y^m,by rw [he,hm,Nat.mul_comm 2 m,pow_mul]⟩
  · have h34 : k ≤ 34 := by
      by_contra! h'
      exact long_three ha hd hc (by omega) (by omega) he
    obtain ⟨p,hp,hpl⟩ := Nat.exists_prime_and_dvd (by omega : l ≠ 1)
    have h3 : 3 ≤ p := by
      have := hp.two_le
      by_contra! ht
      apply h
      rwa [show 2 = p by omega]
    obtain ⟨m,hm⟩ := hpl
    refine Or.inr ⟨hk,h34,h,p,y^m,hp,h3,⟨m,hm⟩,?_⟩
    rw [he,hm,Nat.mul_comm p m,pow_mul]

#print axioms remaining_cases
end JSP546
