import JSP546.Tight20
import JSP546.TightSieve
import JSP546.Force20
import JSP546.LargeGain

namespace JSP546
open Finset

private def coeff20 := [230945,1,2,3,1,5,6,7,2,1,10,11,3,13,14,15,1,17,2,19]

private theorem profile20 {E : ℕ} {D : ℤ}
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ 10 → ∃ x : ℕ,
      (E:ℤ)+i*D=(coeff20[i]?.getD 0:ℤ)*x^2) : Force.Profile E D := by
  intro i hi hi'
  obtain ⟨x,hx⟩ := h i hi hi'
  have t : ∀ i : Fin 11, 1 ≤ i.val →
      (i.val*(coeff20[i.val]?.getD 0)).sqrt^2 = i.val*(coeff20[i.val]?.getD 0) := by decide +kernel
  let b := i*(coeff20[i]?.getD 0)
  have he : (b.sqrt:ℤ)^2=(i:ℤ)*(coeff20[i]?.getD 0:ℤ) := by
    exact_mod_cast (show b.sqrt^2=i*(coeff20[i]?.getD 0) from t ⟨i,by omega⟩ hi)
  exact ⟨b.sqrt*(x:ℤ),by rw [hx,mul_pow,he]; ring⟩

theorem square_20 {a d y : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d) :
    ∏ i ∈ range 20, (a+i*d) ≠ y^2 := by
  intro eq
  obtain ⟨c,x,h,he,hn⟩ := tight_square_coeffs ha hd hc (by decide) eq
  have hh : 190 ≤ Real.log (a+19*d : ℕ) := by
    rcases Tight.sound (by decide) hc h he hn Tight.check20 with hg|hg
    · change (List.range 20).map c = coeff20 at hg
      have H (i : ℕ) (hi : i<20) : a+i*d=(coeff20[i]?.getD 0)*(x i)^2 := by
        rw [← hg,List.getElem?_eq_getElem (by simpa using hi)]
        simpa using (h i hi).2
      have he0 : a = 230945*(x 0)^2 := by simpa [coeff20] using H 0 (by decide)
      apply Force.height20 (D:=(d:ℤ)) ha (by omega) he0
      apply profile20
      intro i _ hi
      exact ⟨x i,by exact_mod_cast H i (by omega)⟩
    · change (List.range 20).map c = coeff20.reverse at hg
      have H (i : ℕ) (hi : i≤19) :
          a+(19-i)*d=(coeff20[i]?.getD 0)*(x (19-i))^2 := by
        have hg' : c (19-i) = coeff20[i]?.getD 0 := by
          have hh := congrArg (fun l : List ℕ => l[19-i]?) hg
          simp only [List.getElem?_map,List.getElem?_range (by omega : 19-i<20),
            Option.map_some] at hh
          have ht : ∀ i : Fin 20, coeff20.reverse[19-i.val]? = coeff20[i.val]? := by decide
          rw [← ht ⟨i,by omega⟩,← hh]; rfl
        rw [← hg']
        exact (h _ (by omega)).2
      have hend : a+19*d = 230945*(x 19)^2 := H 0 (by decide)
      apply Force.height20 (D:=-(d:ℤ)) (by omega) le_rfl hend
      apply profile20
      intro i _ hi
      refine ⟨x (19-i),?_⟩
      have e := H i (by omega)
      have h' : ((a:ℤ)+((19-i:ℕ):ℤ)*d)=(coeff20[i]?.getD 0:ℤ)*(x (19-i):ℤ)^2 := by
        exact_mod_cast e
      rw [← h',Nat.cast_sub (by omega : i≤19)]
      push_cast
      ring
  exact large_exclusion (n:=19) ha hd hc (by decide : 2≤2)
    ⟨by decide,by decide,Or.inl ⟨rfl,hh⟩⟩ eq

#print axioms square_20
end JSP546
