import JSP546.Capacity
import JSP546.Isolated
import JSP546.SharpDef
import Mathlib.Algebra.BigOperators.Associated

namespace JSP546.Sharp
open Finset

theorem suffix {a d n y m N : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d)
    (hn : 34≤n) (hu : n≤99) (eq : block a d n = y^2)
    (hm : m≤n) (hN : n≤N) :
    ∃ A : ℕ, 0<A ∧ A.Coprime d ∧ 10500 ≤ A+m*d ∧
      ∀ p ∈ (block A d m).primeFactors, N<p → 2 ≤ peak A d m p := by
  let A := a+(n-m)*d
  have he (i : ℕ) : A+i*d = a+(n-m+i)*d := by
    unfold A
    rw [add_mul,add_assoc]
  refine ⟨A,by unfold A; omega, (Nat.coprime_add_mul_right_left a d _).mpr hc,?_,?_⟩
  · rw [he,Nat.sub_add_cancel hm]
    exact (capacity_lower ha hd hc hn hu eq).le
  intro p hp hp'
  obtain ⟨hpp,hdiv,_⟩ := Nat.mem_primeFactors.mp hp
  unfold block at hdiv
  obtain ⟨i,hi,hi'⟩ := (hpp.prime.dvd_finsetProd_iff (fun i => A+i*d)).mp hdiv
  have his := mem_range.mp hi
  apply le_trans _ (valuation_le_peak (i:=i) (by omega))
  rw [he] at hi' ⊢
  exact isolated_factor ha hc eq (by omega) hpp (by omega) (by omega) hi'

#print axioms suffix
end JSP546.Sharp
