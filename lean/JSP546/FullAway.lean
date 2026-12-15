import Mathlib.Data.Nat.Factorization.Basic

namespace JSP546

def FullAway (m C U : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → ¬ p ∣ C → p ∣ U → m ≤ U.factorization p

end JSP546
