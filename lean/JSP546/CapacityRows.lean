import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.Nat.Prime.Basic

/-! Integer upper bounds for the prime powers in a short square product. -/
namespace JSP546.Capacity
open Nat

def smallPrimes : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101]

theorem prime_mem : ∀ i : Fin 103, i.val.Prime → i.val ∈ smallPrimes := by decide +kernel

def facOrder (n p : ℕ) : ℕ :=
  n/p + n/p^2 + n/p^3 + n/p^4 + n/p^5 + n/p^6

def exponent (n B : ℕ) (omitTwo : Bool) (p : ℕ) : ℕ :=
  if omitTwo && p == 2 then 0 else
  2*((facOrder n p + Nat.log p B)/2)

def cap (n B : ℕ) (omitTwo : Bool) : ℕ :=
  (smallPrimes.map fun p => p^exponent n B omitTwo p).prod

def test (n lo hi : ℕ) : Prop :=
  n^n * cap n hi false < n ! * (max (3*n+1) lo)^n

instance (n lo hi : ℕ) : Decidable (test n lo hi) := by unfold test; infer_instance

def pass (n : ℕ) : Prop :=
  cap n (3*n) false < (n+2)^(n+1) ∧
  cap n (3*n) true < n ! * 2^n ∧
  test n 0 242 ∧ test n 243 840 ∧ test n 841 3720 ∧
  test n 3721 6888 ∧ test n 6889 9408 ∧ test n 9409 10200 ∧ test n 10201 10500

instance (n : ℕ) : Decidable (pass n) := by unfold pass; infer_instance

set_option maxRecDepth 8000 in
set_option maxHeartbeats 100000000 in
theorem checked : ∀ n : Fin 100, 34 ≤ n.val → pass n.val := by decide +kernel

#print axioms checked
end JSP546.Capacity
