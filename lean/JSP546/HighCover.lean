import JSP546.High6P5
import JSP546.High6P7
import JSP546.High6P11
import JSP546.High6P13
import JSP546.High6P17
import JSP546.High6P19
import JSP546.High6P23
import JSP546.High6P29
import JSP546.High6P31
import JSP546.High7P5
import JSP546.High7P7
import JSP546.High7P11
import JSP546.High7P13
import JSP546.High7P17
import JSP546.High7P19
import JSP546.High7P23
import JSP546.High7P29
import JSP546.High7P31
import JSP546.High8P5
import JSP546.High8P7
import JSP546.High8P11
import JSP546.High8P13
import JSP546.High8P17
import JSP546.High8P19
import JSP546.High8P23
import JSP546.High8P29
import JSP546.High8P31
import JSP546.High9P5
import JSP546.High9P7
import JSP546.High9P11
import JSP546.High9P13
import JSP546.High9P17
import JSP546.High9P19
import JSP546.High9P23
import JSP546.High9P29
import JSP546.High9P31
import JSP546.High10P5
import JSP546.High10P7
import JSP546.High11P5
namespace JSP546.High

theorem cover {k l : ℕ} (hk : 6≤k) (hu : k≤11) (hp : l.Prime) (hl : 5≤l) (h31 : l≤31)
    (hs : k≤9 ∨ (k=10 ∧ l≤7) ∨ (k=11 ∧ l=5)) : check k l = true := by
  have ht : ∀ p : Fin 32, p.val.Prime → 5≤p.val →
      p.val=5 ∨ p.val=7 ∨ p.val=11 ∨ p.val=13 ∨ p.val=17 ∨ p.val=19 ∨ p.val=23 ∨ p.val=29 ∨ p.val=31 := by decide +kernel
  have hh : l=5 ∨ l=7 ∨ l=11 ∨ l=13 ∨ l=17 ∨ l=19 ∨ l=23 ∨ l=29 ∨ l=31 := ht ⟨l,by omega⟩ hp hl
  rcases (show k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check6P5
    · exact check6P7
    · exact check6P11
    · exact check6P13
    · exact check6P17
    · exact check6P19
    · exact check6P23
    · exact check6P29
    · exact check6P31
  · rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check7P5
    · exact check7P7
    · exact check7P11
    · exact check7P13
    · exact check7P17
    · exact check7P19
    · exact check7P23
    · exact check7P29
    · exact check7P31
  · rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check8P5
    · exact check8P7
    · exact check8P11
    · exact check8P13
    · exact check8P17
    · exact check8P19
    · exact check8P23
    · exact check8P29
    · exact check8P31
  · rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check9P5
    · exact check9P7
    · exact check9P11
    · exact check9P13
    · exact check9P17
    · exact check9P19
    · exact check9P23
    · exact check9P29
    · exact check9P31
  · rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check10P5
    · exact check10P7
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check11P5
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
#print axioms cover
end JSP546.High
