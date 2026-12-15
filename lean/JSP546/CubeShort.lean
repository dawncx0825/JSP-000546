import JSP546.CubeClass
import JSP546.CubeOriented
import JSP546.SexticClose

namespace JSP546.CubeMap
open Finset

theorem short_point {a d k y : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d)
    (hl : 6≤k) (hu : k≤11) (eq : ∏ i ∈ range k, (a+i*d) = y^3) : Point := by
  obtain ⟨c,x,hf,h⟩ := classify ha hd hc hl hu eq
  simp only [hit,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with (⟨⟨⟨h0,h1⟩,h2⟩,h3⟩|h)|h
  · have u := hf 0 (by omega)
    have v := hf 1 (by omega)
    have w := hf 2 (by omega)
    have z := hf 3 (by omega)
    rw [h0] at u
    rw [h1] at v
    rw [h2] at w
    rw [h3] at z
    exact (four_pure_cubes hd hc ⟨x 0,x 1,x 2,x 3,by simpa using u,by simpa using v,w,z⟩).elim
  · apply oriented (f:=fun i => a+i*d) (d:=d) (x:=x) hl (fun _ => by omega)
      (fun i => (Nat.coprime_add_mul_right_left a d i).mpr hc) hf _ h
    exact Or.inl (fun i _ => by rw [Nat.succ_mul,add_assoc])
  · apply oriented (f:=fun i => a+(k-1-i)*d) (d:=d) (x:=fun i => x (k-1-i)) hl
      (fun _ => by omega) (fun i => (Nat.coprime_add_mul_right_left a d _).mpr hc)
      (fun i _ => hf _ (by omega)) _ h
    right
    intro i hi
    rw [add_assoc,← Nat.succ_mul,show (k-1-(i+1)).succ=k-1-i by omega]

theorem short_cube (lower : Sextic.Lower) (half : Sextic.Half) {a d k y : ℕ}
    (ha : 0<a) (hd : 0<d) (hc : a.Coprime d) (hl : 4≤k) (hu : k≤11)
    (h5 : k≠5) : ∏ i ∈ range k, (a+i*d) ≠ y^3 := by
  by_cases h4 : k=4
  · subst k
    exact four_cube_of_sextic lower half ha hd hc
  intro eq
  obtain ⟨M,D,Y,ho,hM,hD,he⟩ := short_point ha hd hc (by omega) hu eq
  exact hD ((Sextic.even_sextic lower half ho he).resolve_left hM)

#print axioms short_point
#print axioms short_cube
end JSP546.CubeMap
