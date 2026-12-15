import JSP546.OddRows
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.List.Defs

namespace JSP546.OddSharp

def valuation (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => if n = 0 then 0 else if p ∣ n then 1 + valuation p k (n/p) else 0

def rowLoss (n : ℕ) (W : ℕ → ℕ) (p t : ℕ) : ℕ :=
  W t + ((List.range (n+1)).map fun i => W i * valuation p 7 (i-t+(t-i))).sum

def rowValid (n N : ℕ) (W D : ℕ → ℕ) : Bool :=
  ((List.range (n+1)).all fun i => decide
    (27^2*(3*W i+2000)^4*(n^2+4*(2*i-n+(n-2*i))^2) ≤ 4*n^2*3000^4*32^2)) &&
  ((List.range (N+1)).all fun p => !(decide p.Prime) ||
    (List.range (n+1)).all fun t => decide (rowLoss n W p t ≤ D p))

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000000
theorem row9 : rowValid 9 9 W9 D9 = true := by decide +kernel
#print axioms row9
theorem row10 : rowValid 10 10 W10 D10 = true := by decide +kernel
#print axioms row10
theorem row11 : rowValid 11 11 W11 D11 = true := by decide +kernel
#print axioms row11
theorem row12 : rowValid 12 12 W12 D12 = true := by decide +kernel
#print axioms row12
theorem row13 : rowValid 13 13 W13 D13 = true := by decide +kernel
#print axioms row13
theorem row14 : rowValid 14 14 W14 D14 = true := by decide +kernel
#print axioms row14
theorem row15 : rowValid 15 15 W15 D15 = true := by decide +kernel
#print axioms row15
theorem row16 : rowValid 16 16 W16 D16 = true := by decide +kernel
#print axioms row16
theorem row17 : rowValid 17 17 W17 D17 = true := by decide +kernel
#print axioms row17
theorem row18 : rowValid 18 18 W18 D18 = true := by decide +kernel
#print axioms row18
theorem row19 : rowValid 19 22 W19 D19 = true := by decide +kernel
#print axioms row19
theorem row23 : rowValid 23 33 W23 D23 = true := by decide +kernel
#print axioms row23
end JSP546.OddSharp
