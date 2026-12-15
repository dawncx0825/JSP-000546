import JSP546.CubeWindow
import JSP546.FourCertificates

namespace JSP546.CubeMap
open FourSieve

def good (s : Slope) (q z t : ℕ) : Bool :=
  let f := fun i => char q 3 (coeff s i) (z+i*t)
  (List.range 8).all fun i => (List.range i).all fun j => pair (f i) (f j)

def target (s : Slope) (q z t : ℕ) : Bool :=
  (s.h*z+s.l*t)%q == (s.r*t)%q

def test (s : Slope) (q : ℕ) : Bool :=
  (!good s q 1 0 || target s q 1 0) &&
  (List.range q).all fun z => !good s q z 1 || target s q z 1

def packet (s : Slope) : List ℕ → Bool
  | [] => true
  | q::qs => decide (q.Prime ∧ 3 ∣ q-1 ∧ q.Coprime qs.prod) &&
     test s q && packet s qs

def qs := [7,13,19,31,37,43,61]
set_option maxHeartbeats 200000000
set_option maxRecDepth 8000

theorem checked : (15*2^24 ≤ qs.prod) ∧
    (slopes.all fun s => decide (s.h ≤ 2 ∧ s.l ≤ 10 ∧ s.r ≤ 3*s.h ∧ 0 < s.l+s.h) &&
      packet s qs) = true := by decide +kernel

#print axioms checked
end JSP546.CubeMap
