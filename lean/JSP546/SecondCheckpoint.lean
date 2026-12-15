import JSP546.Checkpoint
import JSP546.Twenty
import JSP546.CenterExclusion
import JSP546.SharpSuffix
namespace JSP546
open Finset
theorem even_34 {a d k y l : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d)
    (hk : 4≤k) (hu : k≤34) (hl : 2 ∣ l) : ∏ i ∈ range k, (a+i*d) ≠ y^l := by
  by_cases h : k≤19
  · exact even_nineteen ha hd hc hk h hl
  obtain ⟨m,rfl⟩ := hl
  rw [Nat.mul_comm 2 m,pow_mul]
  by_cases h20 : k=20
  · subst k
    exact square_20 ha hd hc
  exact center_exclusion ha hd hc (by omega) hu

theorem second_checkpoint {a d k y l : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d)
    (hk : 4≤k) (hl : 2≤l) (eq : ∏ i ∈ range k, (a+i*d) = y^l) :
    (35 ≤ k ∧ k ≤ 100 ∧ 10500 < a+(k-1)*d ∧ Real.log (a+(k-1)*d : ℕ) < 24 ∧
      ∃ z : ℕ, ∏ i ∈ range k, (a+i*d) = z^2) ∨
    (k=4 ∧ (cube_row a d 6 1 4 9 ∨ cube_row a d 9 4 1 6)) ∨
    (6 ≤ k ∧ k ≤ 34 ∧ ∃ p z : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ l ∧
       ∏ i ∈ range k, (a+i*d) = z^p) := by
  rcases checkpoint ha hd hc hk hl eq with ⟨_,hu,h,z,hz⟩|h
  · have h35 : 35 ≤ k := by
      by_contra! h'
      exact even_34 ha hd hc hk (by omega) (by decide : 2 ∣ 2) hz
    refine Or.inl ⟨h35,hu,?_,?_,z,hz⟩
    · apply capacity_lower ha hd hc (by omega) (by omega) (y:=z)
      unfold block
      rwa [Nat.sub_add_cancel (by omega : 1≤k)]
    · by_contra! h'
      exact h ⟨by omega,by omega,Or.inr ⟨by omega,Or.inr ⟨by omega,h'⟩⟩⟩
  · exact Or.inr h
#print axioms even_34
#print axioms second_checkpoint
end JSP546
