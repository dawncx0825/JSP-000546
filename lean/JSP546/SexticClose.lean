import JSP546.GenusTwo
import JSP546.SexticStart

namespace JSP546

theorem four_cube_of_sextic (lower : Sextic.Lower) (half : Sextic.Half)
    {a d y : ℕ} (ha : 0 < a) (hd : 0 < d) (hc : a.Coprime d) :
    block a d 3 ≠ y^3 := by
  intro eq
  obtain ⟨X,D,Y,hX,_,hne,⟨M,hM⟩,ho,h⟩ := genus_two_odd_of_cube ha hd hc eq
  rw [hM] at h
  push_cast at h
  have := Sextic.even_sextic lower half (by exact_mod_cast ho : ¬ (2:ℤ) ∣ (D:ℤ)) h
  omega

#print axioms four_cube_of_sextic
end JSP546
