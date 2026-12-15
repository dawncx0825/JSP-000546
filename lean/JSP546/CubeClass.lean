import Mathlib.Tactic.IntervalCases
import JSP546.CubeUsable
import JSP546.CubeMap6
import JSP546.CubeMap7
import JSP546.CubeMap8
import JSP546.CubeMap9
import JSP546.CubeMap10
import JSP546.CubeMap11
namespace JSP546.CubeMap
open Finset

theorem classify {a d y k : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d)
    (hl : 6≤k) (hu : k≤11) (eq : ∏ i ∈ range k, (a+i*d) = y^3) :
    ∃ c x : ℕ → ℕ, (∀ i < k, a+i*d=c i*(x i)^3) ∧ hit k c = true := by
  have hb : block a d (k-1) = y^3 := by
    unfold block
    rwa [Nat.sub_add_cancel (by omega : 1≤k)]
  obtain ⟨J,x,hJ,hx⟩ := peak_coeffs ha hd hc (by decide) hb
  let v := if 7<k then J 7 else 0
  let c := line k (J 2) (J 3) (J 5) v
  have hh : ∀ i < k, a+i*d=c i*(x i)^3 := by
    intro i hi
    have h := hx i (by omega)
    rw [Nat.sub_add_cancel (by omega : 1≤k)] at h
    unfold c line v
    by_cases h7 : 7<k
    · have hp : ((range k).filter Nat.Prime) = {2,3,5,7} := by interval_cases k <;> decide
      rw [hp] at h
      simp only [prod_insert (by decide : (2:ℕ) ∉ ({3,5,7}:Finset ℕ)),
        prod_insert (by decide : (3:ℕ) ∉ ({5,7}:Finset ℕ)),
        prod_insert (by decide : (5:ℕ) ∉ ({7}:Finset ℕ)),prod_singleton] at h
      simpa only [h7,ite_true,mul_assoc] using h
    · have hle : k ≤ 7 := by omega
      have hp : ((range k).filter Nat.Prime) = {2,3,5} := by interval_cases k <;> decide
      rw [hp] at h
      simp only [prod_insert (by decide : (2:ℕ) ∉ ({3,5}:Finset ℕ)),
        prod_insert (by decide : (3:ℕ) ∉ ({5}:Finset ℕ)),prod_singleton] at h
      simpa only [h7,ite_false,mul_one,mul_assoc] using h
  refine ⟨c,x,hh,?_⟩
  have h : check k = true := by
    interval_cases k
    · exact check6
    · exact check7
    · exact check8
    · exact check9
    · exact check10
    · exact check11
  have hj (p : ℕ) : J p ∈ List.range (k+1) := List.mem_range.mpr (by have := hJ p; omega)
  have hv : v ∈ List.range (if 7<k then k+1 else 1) := by
    unfold v
    split
    · exact hj 7
    · decide
  rw [check,List.all_eq_true] at h
  have h2 := h _ (hj 2)
  rw [List.all_eq_true] at h2
  have h3 := h2 _ (hj 3)
  rw [List.all_eq_true] at h3
  have h5 := h3 _ (hj 5)
  rw [List.all_eq_true] at h5
  have hv' := h5 _ hv
  change (bits 7 c k == 0 || bits 9 c k == 0 || hit k c) = true at hv'
  simpa [usable hc (by decide) mask7 hu hh,usable hc (by decide) mask9 hu hh] using hv'

#print axioms classify
end JSP546.CubeMap
