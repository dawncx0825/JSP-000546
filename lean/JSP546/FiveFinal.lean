import JSP546.FiveSquare
import JSP546.FiveCubic
import JSP546.FiveHigh
import JSP546.CubeEighteen

namespace JSP546
open Finset

theorem five_cube {a d y : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d) :
    block a d 4 ≠ y^3 := by
  intro eq
  obtain ⟨x,y,z,hxy,hz,he⟩ := FiveSieve.cubic_reduction ha hd hc eq
  exact CubeEighteen.descent hxy hz he

theorem five_all {a d y l : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d)
    (hl : 2 ≤ l) : ∏ i ∈ range 5, (a+i*d) ≠ y^l := by
  obtain ⟨p,hp,m,rfl⟩ := Nat.exists_prime_and_dvd (by omega : l ≠ 1)
  rw [Nat.mul_comm p m,pow_mul]
  by_cases h : 5 ≤ p
  · exact FiveSieve.five_high_prime ha hd hc h hp
  have : p=2 ∨ p=3 := (show ∀ q : Fin 5, q.val.Prime → q.val=2 ∨ q.val=3 by decide)
    ⟨p,by omega⟩ hp
  rcases this with rfl|rfl
  · exact five_square ha hd hc
  · exact five_cube ha hd hc

#print axioms five_cube
#print axioms five_all
end JSP546
