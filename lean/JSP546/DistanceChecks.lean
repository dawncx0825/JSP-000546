import JSP546.FourCertificates
import Mathlib.Data.Nat.Dist

/-! Projective checks for six constrained terms, with a possible missing term. -/
namespace JSP546.Distance
open FourSieve

def coeff (j i : ℕ) : ℕ := if j=11 then 1 else Nat.dist i j

def good6 (q l j z t : ℕ) : Bool :=
  let a := char q l (coeff j 0) z
  let b := char q l (coeff j 1) (z+t)
  let c := char q l (coeff j 2) (z+2*t)
  let d := char q l (coeff j 3) (z+3*t)
  let e := char q l (coeff j 4) (z+4*t)
  let f := char q l (coeff j 5) (z+5*t)
  pair a b && pair a c && pair a d && pair a e && pair a f &&
  pair b c && pair b d && pair b e && pair b f &&
  pair c d && pair c e && pair c f && pair d e && pair d f && pair e f

def hit (j q z t : ℕ) : Bool :=
  if j=11 then t == 0 else (z+j*t)%q == 0

def test (q l j : ℕ) : Bool :=
  (!good6 q l j 1 0 || hit j q 1 0) &&
  (List.range q).all fun z => !good6 q l j z 1 || hit j q z 1

def valid (l j : ℕ) : List ℕ → Bool
  | [] => true
  | q::qs => decide (q.Prime ∧ l ∣ q-1 ∧ 10<q ∧ q.Coprime (product qs)) &&
      test q l j && valid l j qs

def limit (l : ℕ) := if l=5 then 2^129 else 2^86
def expn (l j : ℕ) := if j=11 then 1 else l

def cert (l j : ℕ) (qs : List ℕ) : Bool :=
  valid l j qs && decide (limit l ≤ (product qs)^expn l j)

def witness (l j : ℕ) : List ℕ :=
  match l with
  | 5 => if j=11 then [11,31,41,61,71,101,131,151,181,191,211,241,251,271,281,311,331,401,421]
    else [11,31,41,61,71]
  | 7 => if j=11 then [29,43,71,113,127,197,211,239,281,337,379,421] else [29,43,71]
  | 11 => if j=11 then [23,67,89,199,331,353,397,419,463,617,661] else [23,67]
  | 13 => if j=11 then [53,79,131,157,313,443,521,547,599,677,859] else [53,79]
  | 17 => [103]
  | 19 => [191]
  | 23 => [47]
  | 29 => [59]
  | 31 => [311]
  | _ => []

def passed (l : ℕ) : Bool :=
  (List.range 12).all fun j => decide (17 ≤ l ∧ j=11) || cert l j (witness l j)

set_option maxRecDepth 10000
set_option maxHeartbeats 500000000
theorem pass5 : passed 5 = true := by decide +kernel
#print axioms pass5
theorem pass7 : passed 7 = true := by decide +kernel
#print axioms pass7
theorem pass11 : passed 11 = true := by decide +kernel
#print axioms pass11
theorem pass13 : passed 13 = true := by decide +kernel
#print axioms pass13
theorem pass17 : passed 17 = true := by decide +kernel
#print axioms pass17
theorem pass19 : passed 19 = true := by decide +kernel
#print axioms pass19
theorem pass23 : passed 23 = true := by decide +kernel
#print axioms pass23
theorem pass29 : passed 29 = true := by decide +kernel
#print axioms pass29
theorem pass31 : passed 31 = true := by decide +kernel
#print axioms pass31
end JSP546.Distance
