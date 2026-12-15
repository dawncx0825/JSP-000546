import JSP546.MediumSquare
import JSP546.MediumCoeffs

/-! Reduction to two simultaneous quadratic equations at lengths eight through ten. -/
open Nat Finset
namespace JSP546

private theorem term_at {a d k : ℕ} {c x : ℕ → ℕ} {p : List ℕ}
    (h : ∀ i < k, c i ∣ 210 ∧ a+i*d = c i*(x i)^2)
    (he : (List.range k).map c = p) (i : ℕ) (hi : i < k) :
    a+i*d = p[i]?.getD 0 * (x i)^2 := by
  rw [← he, List.getElem?_eq_getElem (by simpa using hi)]
  simpa using (h i hi).2

theorem eight_square {a d y : ℕ} (ha : 0 < a) (hd : 0 < d) (hc : a.Coprime d)
    (desc : ∀ q t r s : ℕ, 0 < t → q^2+105*t^2=r^2 → q^2+210*t^2=s^2 → False) :
    ∏ i ∈ range 8, (a+i*d) ≠ y^2 := by
  intro eq
  obtain ⟨c,x,h,he,hn⟩ := medium_square_coeffs ha hd hc (by decide) (by decide) eq
  have hpos (i : ℕ) (hi : i < 8) : 0 < x i := by
    by_contra! he'
    have hm := (h i hi).2
    rw [Nat.eq_zero_of_le_zero he', zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero] at hm
    omega
  rcases MediumSquare.sound (by decide) hc h he hn MediumSquare.check8 with hg|hg
  · have g0 : a+0*d = 35*(x 0)^2 := term_at h hg 0 (by decide)
    have g3 : a+3*d = 3*(x 3)^2 := term_at h hg 3 (by decide)
    have g4 : a+4*d = 1*(x 4)^2 := term_at h hg 4 (by decide)
    have g6 : a+6*d = 6*(x 6)^2 := term_at h hg 6 (by decide)
    refine desc (6*x 6) (x 0) (3*x 4) (6*x 3) (hpos 0 (by decide)) ?_ ?_
    · linarith only [g0,g4,g6]
    · linarith only [g0,g3,g6]
  · have g7 : a+7*d = 35*(x 7)^2 := term_at h hg 7 (by decide)
    have g4 : a+4*d = 3*(x 4)^2 := term_at h hg 4 (by decide)
    have g3 : a+3*d = 1*(x 3)^2 := term_at h hg 3 (by decide)
    have g1 : a+1*d = 6*(x 1)^2 := term_at h hg 1 (by decide)
    refine desc (6*x 1) (x 7) (3*x 3) (6*x 4) (hpos 7 (by decide)) ?_ ?_
    · linarith only [g7,g3,g1]
    · linarith only [g7,g4,g1]

#print axioms eight_square

theorem nine_square {a d y : ℕ} (ha : 0 < a) (hd : 0 < d) (hc : a.Coprime d)
    (desc : ∀ q t r s : ℕ, 0 < t → q^2+t^2=r^2 → q^2+15*t^2=s^2 → False) :
    ∏ i ∈ range 9, (a+i*d) ≠ y^2 := by
  intro eq
  obtain ⟨c,x,h,he,hn⟩ := medium_square_coeffs ha hd hc (by decide) (by decide) eq
  have hpos (i : ℕ) (hi : i < 9) : 0 < x i := by
    by_contra! he'
    have hm := (h i hi).2
    rw [Nat.eq_zero_of_le_zero he', zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero] at hm
    omega
  rcases MediumSquare.sound (by decide) hc h he hn MediumSquare.check9 with hg|hg
  · have g0 : a+0*d = 70*(x 0)^2 := term_at h hg 0 (by decide)
    have g1 : a+1*d = 1*(x 1)^2 := term_at h hg 1 (by decide)
    have g5 : a+5*d = 5*(x 5)^2 := term_at h hg 5 (by decide)
    have g7 : a+7*d = 7*(x 7)^2 := term_at h hg 7 (by decide)
    refine desc (x 7) (2*x 0) (x 5) (x 1) (Nat.mul_pos (by decide) (hpos 0 (by decide))) ?_ ?_
    · linarith only [g0,g5,g7]
    · linarith only [g0,g1,g7]
  · have g8 : a+8*d = 70*(x 8)^2 := term_at h hg 8 (by decide)
    have g7 : a+7*d = 1*(x 7)^2 := term_at h hg 7 (by decide)
    have g3 : a+3*d = 5*(x 3)^2 := term_at h hg 3 (by decide)
    have g1 : a+1*d = 7*(x 1)^2 := term_at h hg 1 (by decide)
    refine desc (x 1) (2*x 8) (x 3) (x 7) (Nat.mul_pos (by decide) (hpos 8 (by decide))) ?_ ?_
    · linarith only [g8,g3,g1]
    · linarith only [g8,g7,g1]

#print axioms nine_square

theorem ten_square {a d y : ℕ} (ha : 0 < a) (hd : 0 < d) (hc : a.Coprime d)
    (desc : ∀ q t r s : ℕ, 0 < t → q^2+t^2=r^2 → q^2+15*t^2=s^2 → False) :
    ∏ i ∈ range 10, (a+i*d) ≠ y^2 := by
  intro eq
  obtain ⟨c,x,h,he,hn⟩ := medium_square_coeffs ha hd hc (by decide) (by decide) eq
  have hpos (i : ℕ) (hi : i < 10) : 0 < x i := by
    by_contra! he'
    have hm := (h i hi).2
    rw [Nat.eq_zero_of_le_zero he', zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero] at hm
    omega
  rcases MediumSquare.sound (by decide) hc h he hn MediumSquare.check10 with hg|hg
  · have g0 : a+0*d = 70*(x 0)^2 := term_at h hg 0 (by decide)
    have g1 : a+1*d = 1*(x 1)^2 := term_at h hg 1 (by decide)
    have g5 : a+5*d = 5*(x 5)^2 := term_at h hg 5 (by decide)
    have g7 : a+7*d = 7*(x 7)^2 := term_at h hg 7 (by decide)
    refine desc (x 7) (2*x 0) (x 5) (x 1) (Nat.mul_pos (by decide) (hpos 0 (by decide))) ?_ ?_
    · linarith only [g0,g5,g7]
    · linarith only [g0,g1,g7]
  · have g9 : a+9*d = 70*(x 9)^2 := term_at h hg 9 (by decide)
    have g8 : a+8*d = 1*(x 8)^2 := term_at h hg 8 (by decide)
    have g4 : a+4*d = 5*(x 4)^2 := term_at h hg 4 (by decide)
    have g2 : a+2*d = 7*(x 2)^2 := term_at h hg 2 (by decide)
    refine desc (x 2) (2*x 9) (x 4) (x 8) (Nat.mul_pos (by decide) (hpos 9 (by decide))) ?_ ?_
    · linarith only [g9,g4,g2]
    · linarith only [g9,g8,g2]

#print axioms ten_square

end JSP546
