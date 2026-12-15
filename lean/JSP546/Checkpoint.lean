import JSP546.ThroughEleven
import JSP546.TwelveNineteen
import JSP546.FiveFinal
import JSP546.LargeGain
import JSP546.CubeRay

namespace JSP546
open Finset

theorem even_nineteen {a d k y l : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d)
    (hk : 4≤k) (hu : k≤19) (hl : 2 ∣ l) :
    ∏ i ∈ range k, (a+i*d) ≠ y^l := by
  by_cases h : k ≤ 11
  · exact through_eleven ha hd hc hk h hl
  obtain ⟨m,rfl⟩ := hl
  rw [Nat.mul_comm 2 m,pow_mul]
  have h12 : 12≤k := by omega
  interval_cases k
  · exact square_12 ha hd hc
  · exact square_13 ha hd hc
  · exact square_14 ha hd hc
  · exact square_15 ha hd hc
  · exact square_16 ha hd hc
  · exact square_17 ha hd hc
  · exact square_18 ha hd hc
  · exact square_19 ha hd hc

theorem checkpoint {a d k y l : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d)
    (hk : 4≤k) (hl : 2≤l) (eq : ∏ i ∈ range k, (a+i*d) = y^l) :
    (20 ≤ k ∧ k ≤ 100 ∧ ¬LargeRange (k-1) (Real.log (a+(k-1)*d : ℕ)) ∧
      ∃ z : ℕ, ∏ i ∈ range k, (a+i*d) = z^2) ∨
    (k=4 ∧ (cube_row a d 6 1 4 9 ∨ cube_row a d 9 4 1 6)) ∨
    (6 ≤ k ∧ k ≤ 34 ∧ ∃ p z : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ l ∧
       ∏ i ∈ range k, (a+i*d) = z^p) := by
  rcases residual ha hd hc hk hl eq with ⟨_,h100,z,hz⟩|h|⟨h5,h34,p,z,hp,h3,hpl,hz⟩
  · have h20 : 20 ≤ k := by
      by_contra! h
      exact even_nineteen ha hd hc hk (by omega) (by decide : 2 ∣ 2) hz
    refine Or.inl ⟨h20,h100,?_,z,hz⟩
    intro hr
    apply large_exclusion ha hd hc (by decide : 2 ≤ 2) hr (y:=z)
    unfold block
    rwa [Nat.sub_add_cancel (by omega : 1≤k)]
  · exact Or.inr (Or.inl h)
  · by_cases h : k=5
    · subst k
      exact (five_all ha hd hc hl eq).elim
    · exact Or.inr (Or.inr ⟨by omega,h34,p,z,hp,h3,hpl,hz⟩)

#print axioms even_nineteen
#print axioms checkpoint
end JSP546
