import JSP546.SharpDef
import JSP546.SharpCheck

/-! Correctness of the integer checks for the weighted prime losses. -/
namespace JSP546.Sharp
open Nat Finset

private theorem valuation_eq {p : ℕ} (hp : p.Prime) {k n : ℕ} (hn : n < p^k) :
    valuation p k n = n.factorization p := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at hn
    rw [show n = 0 by omega, valuation, Nat.factorization_zero]
    rfl
  | succ k ih =>
    rw [valuation]
    by_cases he : n = 0
    · simp [he]
    rw [ite_eq_right he]
    split_ifs with hd
    · obtain ⟨m,rfl⟩ := hd
      have hm : m ≠ 0 := by rintro rfl; simp at he
      rw [Nat.mul_div_cancel_left _ hp.pos, factorization_mul hp.ne_zero hm,
        Finsupp.add_apply,hp.factorization_self,ih]
      rw [pow_succ'] at hn
      exact Nat.lt_of_mul_lt_mul_left hn
    · exact (factorization_eq_zero_of_not_dvd hd).symm

private theorem loss_eq {p n t : ℕ} (W : ℕ → ℕ) (hp : p.Prime)
    (ht : t ≤ n) (hn : n ≤ 99) : rowLoss n W p t = Loss n W p t := by
  have hs (f : ℕ → ℕ) (m : ℕ) :
      ((List.range m).map f).sum = ∑ i ∈ range m, f i := by
    induction m with
    | zero => simp
    | succ m ih => rw [List.sum_range_succ, Finset.sum_range_succ, ih]
  rw [rowLoss, Loss, hs]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have hu := Nat.pow_le_pow_left hp.two_le 7
  rw [valuation_eq hp (show i-t+(t-i)<p^7 by omega)]

private theorem checked {n N : ℕ} {W D : ℕ → ℕ} (hn : n ≤ 99)
    (hv : rowValid n N W D = true) :
    (∀ i ≤ n, (3*W i+2000)^4*(n^2+4*(2*i-n+(n-2*i))^2) ≤ 4*n^2*3000^4) ∧
    (∀ p ≤ N, Nat.Prime p → ∀ t ≤ n, Loss n W p t ≤ D p) := by
  rw [rowValid,Bool.and_eq_true,List.all_eq_true,List.all_eq_true] at hv
  refine ⟨fun i hi => of_decide_eq_true (hv.1 i (List.mem_range.mpr (by omega))),?_⟩
  intro p hp hprime t ht
  have hm := hv.2 p (List.mem_range.mpr (by omega))
  rw [decide_eq_true hprime,Bool.not_true,Bool.false_or,List.all_eq_true] at hm
  rw [← loss_eq W hprime ht hn]
  exact of_decide_eq_true (hm t (List.mem_range.mpr (by omega)))

theorem loss34 :
    (∀ i ≤ 34, (3*W34 i+2000)^4*(34^2+4*(2*i-34+(34-2*i))^2) ≤ 4*34^2*3000^4) ∧
    (∀ p ≤ 36, Nat.Prime p → ∀ t ≤ 34, Loss 34 W34 p t ≤ D34 p) :=
  checked (by decide) row34

#print axioms loss34

theorem loss37 :
    (∀ i ≤ 37, (3*W37 i+2000)^4*(37^2+4*(2*i-37+(37-2*i))^2) ≤ 4*37^2*3000^4) ∧
    (∀ p ≤ 42, Nat.Prime p → ∀ t ≤ 37, Loss 37 W37 p t ≤ D37 p) :=
  checked (by decide) row37

#print axioms loss37

theorem loss43 :
    (∀ i ≤ 43, (3*W43 i+2000)^4*(43^2+4*(2*i-43+(43-2*i))^2) ≤ 4*43^2*3000^4) ∧
    (∀ p ≤ 49, Nat.Prime p → ∀ t ≤ 43, Loss 43 W43 p t ≤ D43 p) :=
  checked (by decide) row43

#print axioms loss43

theorem loss50 :
    (∀ i ≤ 50, (3*W50 i+2000)^4*(50^2+4*(2*i-50+(50-2*i))^2) ≤ 4*50^2*3000^4) ∧
    (∀ p ≤ 64, Nat.Prime p → ∀ t ≤ 50, Loss 50 W50 p t ≤ D50 p) :=
  checked (by decide) row50

#print axioms loss50

theorem loss65 :
    (∀ i ≤ 65, (3*W65 i+2000)^4*(65^2+4*(2*i-65+(65-2*i))^2) ≤ 4*65^2*3000^4) ∧
    (∀ p ≤ 99, Nat.Prime p → ∀ t ≤ 65, Loss 65 W65 p t ≤ D65 p) :=
  checked (by decide) row65

#print axioms loss65
end JSP546.Sharp
