import JSP546.OddDef
import JSP546.OddCheck

/-! Correctness of the integer checks for the weighted prime losses. -/
namespace JSP546.OddSharp
open Nat Finset JSP546.Sharp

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
    (∀ i ≤ n, 27^2*(3*W i+2000)^4*(n^2+4*(2*i-n+(n-2*i))^2) ≤ 4*n^2*3000^4*32^2) ∧
    (∀ p ≤ N, Nat.Prime p → ∀ t ≤ n, Loss n W p t ≤ D p) := by
  rw [rowValid,Bool.and_eq_true,List.all_eq_true,List.all_eq_true] at hv
  refine ⟨fun i hi => of_decide_eq_true (hv.1 i (List.mem_range.mpr (by omega))),?_⟩
  intro p hp hprime t ht
  have hm := hv.2 p (List.mem_range.mpr (by omega))
  rw [decide_eq_true hprime,Bool.not_true,Bool.false_or,List.all_eq_true] at hm
  rw [← loss_eq W hprime ht hn]
  exact of_decide_eq_true (hm t (List.mem_range.mpr (by omega)))

theorem loss9 :
    (∀ i ≤ 9, 27^2*(3*W9 i+2000)^4*(9^2+4*(2*i-9+(9-2*i))^2) ≤ 4*9^2*3000^4*32^2) ∧
    (∀ p ≤ 9, Nat.Prime p → ∀ t ≤ 9, Loss 9 W9 p t ≤ D9 p) :=
  checked (by decide) row9
#print axioms loss9

theorem loss10 :
    (∀ i ≤ 10, 27^2*(3*W10 i+2000)^4*(10^2+4*(2*i-10+(10-2*i))^2) ≤ 4*10^2*3000^4*32^2) ∧
    (∀ p ≤ 10, Nat.Prime p → ∀ t ≤ 10, Loss 10 W10 p t ≤ D10 p) :=
  checked (by decide) row10
#print axioms loss10

theorem loss11 :
    (∀ i ≤ 11, 27^2*(3*W11 i+2000)^4*(11^2+4*(2*i-11+(11-2*i))^2) ≤ 4*11^2*3000^4*32^2) ∧
    (∀ p ≤ 11, Nat.Prime p → ∀ t ≤ 11, Loss 11 W11 p t ≤ D11 p) :=
  checked (by decide) row11
#print axioms loss11

theorem loss12 :
    (∀ i ≤ 12, 27^2*(3*W12 i+2000)^4*(12^2+4*(2*i-12+(12-2*i))^2) ≤ 4*12^2*3000^4*32^2) ∧
    (∀ p ≤ 12, Nat.Prime p → ∀ t ≤ 12, Loss 12 W12 p t ≤ D12 p) :=
  checked (by decide) row12
#print axioms loss12

theorem loss13 :
    (∀ i ≤ 13, 27^2*(3*W13 i+2000)^4*(13^2+4*(2*i-13+(13-2*i))^2) ≤ 4*13^2*3000^4*32^2) ∧
    (∀ p ≤ 13, Nat.Prime p → ∀ t ≤ 13, Loss 13 W13 p t ≤ D13 p) :=
  checked (by decide) row13
#print axioms loss13

theorem loss14 :
    (∀ i ≤ 14, 27^2*(3*W14 i+2000)^4*(14^2+4*(2*i-14+(14-2*i))^2) ≤ 4*14^2*3000^4*32^2) ∧
    (∀ p ≤ 14, Nat.Prime p → ∀ t ≤ 14, Loss 14 W14 p t ≤ D14 p) :=
  checked (by decide) row14
#print axioms loss14

theorem loss15 :
    (∀ i ≤ 15, 27^2*(3*W15 i+2000)^4*(15^2+4*(2*i-15+(15-2*i))^2) ≤ 4*15^2*3000^4*32^2) ∧
    (∀ p ≤ 15, Nat.Prime p → ∀ t ≤ 15, Loss 15 W15 p t ≤ D15 p) :=
  checked (by decide) row15
#print axioms loss15

theorem loss16 :
    (∀ i ≤ 16, 27^2*(3*W16 i+2000)^4*(16^2+4*(2*i-16+(16-2*i))^2) ≤ 4*16^2*3000^4*32^2) ∧
    (∀ p ≤ 16, Nat.Prime p → ∀ t ≤ 16, Loss 16 W16 p t ≤ D16 p) :=
  checked (by decide) row16
#print axioms loss16

theorem loss17 :
    (∀ i ≤ 17, 27^2*(3*W17 i+2000)^4*(17^2+4*(2*i-17+(17-2*i))^2) ≤ 4*17^2*3000^4*32^2) ∧
    (∀ p ≤ 17, Nat.Prime p → ∀ t ≤ 17, Loss 17 W17 p t ≤ D17 p) :=
  checked (by decide) row17
#print axioms loss17

theorem loss18 :
    (∀ i ≤ 18, 27^2*(3*W18 i+2000)^4*(18^2+4*(2*i-18+(18-2*i))^2) ≤ 4*18^2*3000^4*32^2) ∧
    (∀ p ≤ 18, Nat.Prime p → ∀ t ≤ 18, Loss 18 W18 p t ≤ D18 p) :=
  checked (by decide) row18
#print axioms loss18

theorem loss19 :
    (∀ i ≤ 19, 27^2*(3*W19 i+2000)^4*(19^2+4*(2*i-19+(19-2*i))^2) ≤ 4*19^2*3000^4*32^2) ∧
    (∀ p ≤ 22, Nat.Prime p → ∀ t ≤ 19, Loss 19 W19 p t ≤ D19 p) :=
  checked (by decide) row19
#print axioms loss19

theorem loss23 :
    (∀ i ≤ 23, 27^2*(3*W23 i+2000)^4*(23^2+4*(2*i-23+(23-2*i))^2) ≤ 4*23^2*3000^4*32^2) ∧
    (∀ p ≤ 33, Nat.Prime p → ∀ t ≤ 23, Loss 23 W23 p t ≤ D23 p) :=
  checked (by decide) row23
#print axioms loss23

end JSP546.OddSharp
