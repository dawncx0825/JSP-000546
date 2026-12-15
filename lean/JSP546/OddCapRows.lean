import JSP546.CapacityRows

/-! Integer bounds for products with every nonzero valuation at least L. -/
namespace JSP546.OddCap
open Nat

def primes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37]

theorem prime_mem : ∀ i : Fin 41, i.val.Prime → i.val ∈ primes := by decide +kernel

def exponent (n L B : ℕ) (omitTwo : Bool) (p : ℕ) : ℕ :=
  let e := Capacity.facOrder n p + Nat.log p B
  if omitTwo && p == 2 then 0 else if e<L then 0 else
    if n=14 ∧ L=3 then 3*(e/3) else e

def cap (n L B : ℕ) (omitTwo : Bool) : ℕ :=
  (primes.map fun p => p^exponent n L B omitTwo p).prod

def test (n L lo hi : ℕ) : Prop :=
  n^n * cap n L hi false < n ! * (max (3*n+1) lo)^n

instance (n L lo hi : ℕ) : Decidable (test n L lo hi) := by unfold test; infer_instance

def first (n L : ℕ) : Prop :=
  cap n L (3*n) false < (n+2)^(n+1) ∧ cap n L (3*n) true < n ! * 2^n

instance (n L : ℕ) : Decidable (first n L) := by unfold first; infer_instance

set_option maxRecDepth 8000
set_option maxHeartbeats 100000000

theorem checked0 : ∀ i : Fin 10, 9 ≤ i.val → first i.val 11 ∧
    test i.val 11 1 2186 ∧
    test i.val 11 2187 48828124 ∧
    test i.val 11 48828125 1792160394036 ∧
    test i.val 11 1792160394037 116490258898218 ∧
    test i.val 11 116490258898219 562949953421311 := by decide +kernel
#print axioms checked0

theorem checked1 : ∀ i : Fin 11, 10 ≤ i.val → first i.val 7 ∧
    test i.val 7 1 3124 ∧
    test i.val 7 3125 4194303 ∧
    test i.val 7 4194304 268435455 := by decide +kernel
#print axioms checked1

theorem checked2 : ∀ i : Fin 15, 11 ≤ i.val → first i.val 5 ∧
    test i.val 5 1 342 ∧
    test i.val 5 343 14640 ∧
    test i.val 5 14641 1419856 ∧
    test i.val 5 1419857 6436342 ∧
    test i.val 5 6436343 16777215 := by decide +kernel
#print axioms checked2

theorem checked3 : ∀ i : Fin 15, 14 ≤ i.val → first i.val 3 ∧
    test i.val 3 1 168 ∧
    test i.val 3 169 2400 ∧
    test i.val 3 2401 24388 ∧
    test i.val 3 24389 65535 := by decide +kernel
#print axioms checked3

theorem checked4 : ∀ i : Fin 34, 15 ≤ i.val → first i.val 3 ∧
    test i.val 3 1 120 ∧
    test i.val 3 121 288 ∧
    test i.val 3 289 1330 ∧
    test i.val 3 1331 12166 ∧
    test i.val 3 12167 29790 ∧
    test i.val 3 29791 32767 := by decide +kernel
#print axioms checked4
end JSP546.OddCap
