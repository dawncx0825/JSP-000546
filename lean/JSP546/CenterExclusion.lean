import JSP546.CenterBridge
import JSP546.CenterCases
import JSP546.LargeGain
namespace JSP546
open Finset
theorem center_exclusion {a d k y : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d)
    (hl : 21≤k) (hu : k≤34) : ∏ i ∈ range k, (a+i*d) ≠ y^2 := by
  intro eq
  obtain ⟨L,hL,_,hU,h⟩ := center_cases ha hd hc (by omega) hu eq
  obtain _|n := k
  · omega
  change block a d n = y^2 at eq
  have hh : (100:ℝ) ≤ Real.log (a+n*d : ℕ) := by
    rcases h with ⟨b,s,hb,hr⟩|⟨b,s,hb,hr⟩
    · exact center_forward ha hd hc (by omega) eq hL (by omega) hb hr
    · exact center_reverse ha hd (L:=L) (by omega) hb hr
  exact large_exclusion ha hd hc (by decide : 2≤2)
    ⟨by omega,by omega,Or.inr ⟨by omega, Or.inl hh⟩⟩ eq
#print axioms center_exclusion
end JSP546
