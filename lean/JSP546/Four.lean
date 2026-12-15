import Erdos672.NoFourSquaresInAP
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
The four-term square theorem uses M. Piscitelli's proof of Euler's theorem.
The arithmetic core and its license are included in Erdos672/NoFourSquaresInAP.lean
and LICENSE. This wrapper uses the indexed product in JSP546 and allows all even exponents.
-/
namespace JSP546

theorem four_square : ∀ a d y : ℕ, 0 < a → 0 < d → a.gcd d = 1 →
    ∏ i ∈ Finset.range 4, (a + i*d) ≠ y^2 := by
  intro a d y ha hd hg
  simpa only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
    zero_mul, add_zero] using Erdos672.ap4_prod_ne_sq a d y ha hd hg

theorem four_even (a d y l : ℕ) (ha : 0 < a) (hd : 0 < d)
    (hg : a.gcd d = 1) (hl : 2 ∣ l) :
    ∏ i ∈ Finset.range 4, (a + i*d) ≠ y^l := by
  obtain ⟨m, rfl⟩ := hl
  rw [Nat.mul_comm 2 m, pow_mul]
  exact four_square a d (y^m) ha hd hg

#print axioms Erdos672.ap4_prod_ne_sq
#print axioms four_square
#print axioms four_even
end JSP546
