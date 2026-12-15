import JSP546.SexticField
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FinCases

namespace JSP546.Sextic
open NumberField NumberField.Units
noncomputable section

abbrev Bits := Fin 2 × Fin 2 × Fin 2

private theorem split_pow {G : Type*} [CommGroup G] (x : G) (e : ℤ) :
    ∃ (i : Fin 2) (y : G), x^e=x^i.val*y^2 := by
  refine ⟨⟨(e%2).toNat,by omega⟩,x^(e/2),?_⟩
  rw [← zpow_natCast,← zpow_natCast (x^(e/2)),← zpow_mul,← zpow_add]
  congr 1
  simp only [Nat.cast_ofNat]
  omega

private theorem three_generators (hr : rank K = 2) :
    ∃ x y z : (𝓞 K)ˣ, ∀ u : (𝓞 K)ˣ, ∃ a b c : ℤ, u=x^a*y^b*z^c := by
  obtain ⟨ξ,hξ⟩ := IsCyclic.exists_generator (α:=torsion K)
  let f : Fin 2 ≃ Fin (rank K) := finCongr hr.symm
  refine ⟨ξ.val,fundSystem K (f 0),fundSystem K (f 1),?_⟩
  intro u
  obtain ⟨⟨ζ,e⟩,he,_⟩ := exist_unique_eq_mul_prod K u
  obtain ⟨a,ha⟩ := Subgroup.mem_zpowers_iff.mp (hξ ζ)
  refine ⟨a,e (f 0),e (f 1),?_⟩
  change u=ζ.val*∏ i, fundSystem K i ^ e i at he
  rw [he,←ha,Subgroup.coe_zpow,← Equiv.prod_comp f,Fin.prod_univ_two,mul_assoc]

private theorem eight_cover (hr : rank K=2) :
    ∃ f : Bits → (𝓞 K)ˣ, ∀ u : (𝓞 K)ˣ, ∃ i y, u=f i*y^2 := by
  obtain ⟨x,y,z,h⟩ := three_generators hr
  refine ⟨fun i => x^i.1.val*y^i.2.1.val*z^i.2.2.val,?_⟩
  intro u
  obtain ⟨a,b,c,he⟩ := h u
  obtain ⟨i,X,hX⟩ := split_pow x a
  obtain ⟨j,Y,hY⟩ := split_pow y b
  obtain ⟨k,Z,hZ⟩ := split_pow z c
  refine ⟨(i,j,k),X*Y*Z,?_⟩
  change u=x^i.val*y^j.val*z^k.val*(X*Y*Z)^2
  rw [he,hX,hY,hZ,mul_pow,mul_pow]
  rw [mul_mul_mul_comm (x^i.val) (X^2) (y^j.val) (Y^2), mul_mul_mul_comm]

theorem complete_basis (hr : rank K=2) (E : Bits → (𝓞 K)ˣ)
    (hE : ∀ i j y, E i=E j*y^2 → i=j) :
    ∀ u : (𝓞 K)ˣ, ∃ i y, u=E i*y^2 := by
  obtain ⟨f,hf⟩ := eight_cover hr
  choose g h hg using (fun i => hf (E i))
  have hi : Function.Injective g := by
    intro i j he
    apply hE i j (h i / h j)
    rw [hg i,hg j,he,div_pow,mul_assoc,mul_div_cancel]
  intro u
  obtain ⟨i,y,hy⟩ := hf u
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective hi i
  refine ⟨j,y/h j,?_⟩
  rw [hg j,hj,hy,div_pow,mul_assoc]
  simp

#print axioms complete_basis
end
end JSP546.Sextic
