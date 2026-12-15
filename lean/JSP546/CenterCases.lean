import JSP546.CenterSound
import JSP546.CenterCheck0
import JSP546.CenterCheck1
import JSP546.CenterCheck2
import JSP546.CenterCheck3
import JSP546.CenterCheck4
import JSP546.CenterCheck5
namespace JSP546
open Finset
open Center

theorem center_cases {a d y k : ℕ} (ha : 0 < a) (hd : 0 < d) (hc : a.Coprime d)
    (hl : 20 ≤ k) (hu : k ≤ 34) (eq : ∏ i ∈ range k, (a+i*d) = y^2) :
    ∃ L : ℕ, 4 ≤ L ∧ L ≤ 11 ∧ L+10 < k ∧
      (CenterCase a d L false ∨ CenterCase a d L true) := by
  apply Center.sound ha hd hc hl hu eq
  intro i hi
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20
  · exact check21
  · exact check22
  · exact check23

#print axioms center_cases
end JSP546
