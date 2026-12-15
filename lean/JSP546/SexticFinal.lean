import JSP546.SexticPID
import JSP546.SexticHalf
import JSP546.SexticParity
import JSP546.SexticSplit
import JSP546.CubeShort

namespace JSP546.Sextic
open NumberField

theorem descent_inputs : Lower ∧ Half := by
  let _ : IsPrincipalIdealRing (𝓞 K) := pid
  have hr : NumberField.Units.rank K = 2 := by
    rw [NumberField.Units.rank, NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      realK,complexK]
  obtain ⟨lower, split⟩ := split_of_units prime_two hr unit_square
  exact ⟨lower,half_of_split split⟩

theorem no_point : ¬ CubeMap.Point := by
  obtain ⟨lower,half⟩ := descent_inputs
  rintro ⟨M,D,Y,ho,hM,hD,he⟩
  exact hD ((even_sextic lower half ho he).resolve_left hM)

#print axioms descent_inputs
#print axioms no_point
end JSP546.Sextic
