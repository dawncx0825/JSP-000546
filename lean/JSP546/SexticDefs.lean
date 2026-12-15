import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Rat.Defs

/-! Interfaces for elementary descent on the curve y² = x⁶ − 3x³ + 9. -/

namespace JSP546.Sextic
open Polynomial

noncomputable section

def F : ℤ[X] := X^6 - C 3 * X^3 + C 9

def U (u b w : ℤ) : ℤ[X] := C u * X^2 + C b * X + C w

def cubic (a d e f : ℤ) : ℤ[X] := C a * X^3 + C d * X^2 + C e * X + C f

def Admissible (u b w : ℤ) : Prop :=
  2 ∣ u ∧ ¬ 2 ∣ b ∧ 2 ∣ w ∧ ∃ G H : ℚ[X],
    (F.map (Int.castRingHom ℚ)) - G^2 = (U u b w).map (Int.castRingHom ℚ) * H

def Lower : Prop := ∀ u b w : ℤ, Admissible u b w → 4 ∣ u

def Half : Prop := ∀ u b w : ℤ, Admissible u b w → 4 ∣ w →
  ∃ p q r a d e f m t : ℤ, Admissible p q r ∧ ¬ 2 ∣ m ∧ ¬ 2 ∣ t ∧
    (cubic a d e f)^2 - C (t^2)*F = C m * U u b w * (U p q r)^2

end
end JSP546.Sextic
