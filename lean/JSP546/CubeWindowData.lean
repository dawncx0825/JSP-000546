import JSP546.CubeWindow
import Mathlib.Tactic.IntervalCases
namespace JSP546.CubeMap
open Finset

private theorem get_elem {k p j i : ℕ} (hi : i < 8) :
    (elem k p j)[i]?.getD 0 = p^(peakExp (k-1) 3 p j (3+i)) := by
  unfold elem
  rw [List.getElem?_eq_getElem (by simpa using hi)]
  simp

theorem window_data {a d k y : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d)
    (hl : 12 ≤ k) (hu : k≤14) (eq : ∏ i ∈ range k, (a+i*d) = y^3) :
    ∃ r ∈ rows 2, ∃ s ∈ rows 3, ∃ t ∈ rows 5, ∃ v ∈ rows 7,
      ∃ x : ℕ → ℕ, ∀ i < 8, (a+3*d)+i*d=cell r s t v i*(x i)^3 := by
  have hb : block a d (k-1) = y^3 := by
    unfold block
    rwa [Nat.sub_add_cancel (by omega : 1≤k)]
  obtain ⟨J,x,hJ,hx⟩ := peak_coeffs ha hd hc (by decide) hb
  have hm (p : ℕ) := mem_rows ⟨k,by omega⟩ hl ⟨J p,by have := hJ p; omega⟩
    (by change J p ≤ k; have := hJ p; omega)
  refine ⟨_,(hm 2).1,_,(hm 3).2.1,_,(hm 5).2.2.1,_,(hm 7).2.2.2.1,fun i => x (3+i),?_⟩
  intro i hi
  have h := hx (3+i) (by omega)
  have h11 : peakExp (k-1) 3 11 (J 11) (3+i) = 0 :=
    ((hm 11).2.2.2.2 ⟨i,hi⟩).1
  have h13 : peakExp (k-1) 3 13 (J 13) (3+i) = 0 :=
    ((hm 13).2.2.2.2 ⟨i,hi⟩).2
  rw [Nat.sub_add_cancel (by omega : 1≤k)] at h
  rw [add_assoc,← add_mul,h]
  simp only [cell,get_elem hi]
  have hp : ((range k).filter Nat.Prime) = {2,3,5,7,11} ∨
      ((range k).filter Nat.Prime) = {2,3,5,7,11,13} := by interval_cases k <;> decide
  rcases hp with hp|hp <;> rw [hp] <;> norm_num [h11,h13,mul_assoc]
#print axioms window_data
end JSP546.CubeMap
