import JSP546.Long
import JSP546.Consecutive
import JSP546.SquareProgression

/-! Full coverage of long progressions with all positive common differences. -/
namespace JSP546
open Finset

theorem long_square {a d k y : ℕ} (ha : 0 < a) (hd : 0 < d) (hc : a.Coprime d)
    (hk : 101 ≤ k) : ∏ i ∈ range k, (a+i*d) ≠ y^2 := by
  obtain _|n := k
  · omega
  have hn : 100 ≤ n := by omega
  intro eq
  change block a d n = y^2 at eq
  have hH : (2:ℝ)*Real.log (2*(n:ℝ)) ≤ Real.log (a+n*d : ℕ) := by
    by_cases h : d = 1
    · subst d
      exact double_height_of_one ha hn eq
    · exact square_double_height ha (by omega) hc hn eq
  exact exclusion_of_double_height ha hd hc (Or.inr ⟨le_rfl,hn⟩) (by simpa using hH) eq

theorem erdos672_large {a d k y l : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hc : a.gcd d = 1) (hk : 101 ≤ k) (hl : 2 ≤ l) :
    ∏ i ∈ range k, (a+i*d) ≠ y^l := by
  rcases eq_or_lt_of_le hl with rfl|h
  · exact long_square ha hd hc hk
  · exact long_three ha hd hc (by omega) h

#print axioms long_square
#print axioms long_three
#print axioms erdos672_large
end JSP546
