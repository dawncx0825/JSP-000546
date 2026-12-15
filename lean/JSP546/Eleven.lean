import JSP546.MediumSquare
import JSP546.MediumCoeffs

open Nat Finset
namespace JSP546

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 8000 in
theorem check11 : MediumSquare.check 11 [7,1,2,3,1,5,6,7,2,1,10] = true := by
  decide +kernel

private theorem term_eleven {a d : ℕ} {c x : ℕ → ℕ} {p : List ℕ}
    (h : ∀ i < 11, c i ∣ 210 ∧ a+i*d = c i*(x i)^2)
    (he : (List.range 11).map c = p) (i : ℕ) (hi : i < 11) :
    a+i*d = p[i]?.getD 0 * (x i)^2 := by
  rw [← he, List.getElem?_eq_getElem (by simpa using hi)]
  simpa using (h i hi).2

theorem eleven_square {a d y : ℕ} (ha : 0 < a) (hd : 0 < d) (hc : a.Coprime d)
    (desc : ∀ q t r s : ℕ, 0 < t → q^2+3*t^2=r^2 → q^2+10*t^2=s^2 → False) :
    ∏ i ∈ range 11, (a+i*d) ≠ y^2 := by
  intro eq
  obtain ⟨c,x,h,he,hn⟩ := medium_square_coeffs ha hd hc (by decide) (by decide) eq
  have hpos (i : ℕ) (hi : i < 11) : 0 < x i := by
    by_contra! he'
    have hm := (h i hi).2
    rw [Nat.eq_zero_of_le_zero he', zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero] at hm
    omega
  rcases MediumSquare.sound (by decide) hc h he hn check11 with hg|hg
  · have g0 : a+0*d = 7*(x 0)^2 := term_eleven h hg 0 (by decide)
    have g2 : a+2*d = 2*(x 2)^2 := term_eleven h hg 2 (by decide)
    have g4 : a+4*d = 1*(x 4)^2 := term_eleven h hg 4 (by decide)
    have g7 : a+7*d = 7*(x 7)^2 := term_eleven h hg 7 (by decide)
    refine desc (2*x 7) (x 0) (x 4) (2*x 2) (hpos 0 (by decide)) ?_ ?_
    · linarith only [g0,g4,g7]
    · linarith only [g0,g2,g7]
  · have g0 : a+10*d = 7*(x 10)^2 := term_eleven h hg 10 (by decide)
    have g2 : a+8*d = 2*(x 8)^2 := term_eleven h hg 8 (by decide)
    have g4 : a+6*d = 1*(x 6)^2 := term_eleven h hg 6 (by decide)
    have g7 : a+3*d = 7*(x 3)^2 := term_eleven h hg 3 (by decide)
    refine desc (2*x 3) (x 10) (x 6) (2*x 8) (hpos 10 (by decide)) ?_ ?_
    · linarith only [g0,g4,g7]
    · linarith only [g0,g2,g7]

#print axioms eleven_square
end JSP546
