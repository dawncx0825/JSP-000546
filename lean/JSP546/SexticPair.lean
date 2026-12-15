import JSP546.SexticDefs
import Mathlib.Algebra.Polynomial.Degree.Operations

namespace JSP546.Sextic
open Polynomial
noncomputable section

def Fq : ℚ[X] := F.map (Int.castRingHom ℚ)

def Uq (u b w : ℤ) : ℚ[X] := (U u b w).map (Int.castRingHom ℚ)

/-- Takes the value 1 + 2ζ at α. -/
def twist : ℚ[X] := C (2/3:ℚ) * X^3 - 1

/-- One rational candidate for a half. -/
structure Pair (V : ℚ[X]) (c : ℚ) (A B : ℚ[X]) (l : ℚ) : Prop where
  c_ne : c ≠ 0
  l_ne : l ≠ 0
  A_ne : A ≠ 0
  B_ne : B ≠ 0
  A_deg : A.natDegree ≤ 3
  B_deg : B.natDegree ≤ 2
  eqn : A^2 - C c * V * B^2 = C l * Fq

/-- Output requested of the linear algebra step. -/
def Candidates : Prop := Irreducible Fq ∧ ∀ u b w : ℤ, Admissible u b w → 4 ∣ w →
  ∃ (c : ℚ) (A B : ℚ[X]) (l : ℚ) (A' B' : ℚ[X]) (l' : ℚ),
    Pair (Uq u b w) c A B l ∧ Pair (Uq u b w) (-3*c) A' B' l' ∧
    Fq ∣ A'*B - twist*A*B'

/-- Input to the denominator clearing and parity step. -/
def RationalHalf : Prop := ∀ u b w : ℤ, Admissible u b w → 4 ∣ w →
  ∃ (c : ℚ) (A B : ℚ[X]) (l : ℚ), Pair (Uq u b w) c A B l ∧ ∃ t : ℚ, l = t^2

end
end JSP546.Sextic
