import JSP546.SharpRows
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.List.Defs

namespace JSP546.Sharp

def valuation (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => if n = 0 then 0 else if p ∣ n then 1 + valuation p k (n/p) else 0

def rowLoss (n : ℕ) (W : ℕ → ℕ) (p t : ℕ) : ℕ :=
  W t + ((List.range (n+1)).map fun i => W i * valuation p 7 (i-t+(t-i))).sum

def rowValid (n N : ℕ) (W D : ℕ → ℕ) : Bool :=
  ((List.range (n+1)).all fun i => decide
    ((3*W i+2000)^4*(n^2+4*(2*i-n+(n-2*i))^2) ≤ 4*n^2*3000^4)) &&
  ((List.range (N+1)).all fun p => !(decide p.Prime) ||
    (List.range (n+1)).all fun t => decide (rowLoss n W p t ≤ D p))

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000000
theorem row34 : rowValid 34 36 W34 D34 = true := by decide +kernel
#print axioms row34
theorem row37 : rowValid 37 42 W37 D37 = true := by decide +kernel
#print axioms row37
theorem row43 : rowValid 43 49 W43 D43 = true := by decide +kernel
#print axioms row43
theorem row50 : rowValid 50 64 W50 D50 = true := by decide +kernel
#print axioms row50
theorem row65 : rowValid 65 99 W65 D65 = true := by decide +kernel
#print axioms row65
end JSP546.Sharp
