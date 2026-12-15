import JSP546.SexticLocal
import JSP546.SexticThree
import JSP546.SexticClear

namespace JSP546.Sextic
open Polynomial NumberField
noncomputable section

private theorem eval_int (f : ℤ[X]) :
    (f.map (Int.castRingHom (𝓞 K))).eval alpha = aeval alpha f := by
  rw [eval_map,aeval_def]
  rfl

/-- In the class-number-one case each admissible support evaluates to a unit
times a square, up to its odd rational content. -/
theorem unit_square [IsPrincipalIdealRing (𝓞 K)] : UnitSquare := by
  intro u b w had
  obtain ⟨_,hb,_,G,H,he⟩ := had
  obtain ⟨c,x,y,z,ho,hx,hy,hz,r,s,t,hprim⟩ := primitive_triple u b w hb
  have hpoly : U u b w = C c * U x y z := by
    rw [hx,hy,hz]
    simp only [U,map_mul]
    ring
  rw [hpoly,Polynomial.map_mul,Polynomial.map_C,mul_assoc,mul_left_comm] at he
  have hh := normalized_with_witnesses he
  obtain ⟨h3,hp⟩ := primitive_over_integers hprim
  have hd : ((U x y z).map (Int.castRingHom (𝓞 K))).natDegree ≤ 2 := by
    apply le_trans natDegree_map_le
    unfold U
    compute_degree!
  have hF : (F.map (Int.castRingHom (𝓞 K))).eval alpha = 0 :=
    (eval_int F).trans Falpha
  obtain ⟨g,q,hg,hq⟩ := denominator_min hF hd hp hh
  rw [eval_int] at hg hq
  obtain ⟨a,ε,ha⟩ := extract h3 hg (fun p hpp hu hq' => derivative_at hpp (hq p hpp hu hq'))
  refine ⟨a,c,ε,ho,?_⟩
  rw [hpoly,map_mul,aeval_C,ha,← mul_assoc]
  rfl

#print axioms unit_square
end
end JSP546.Sextic
