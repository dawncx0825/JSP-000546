import JSP546.SmallSquare
import JSP546.ShortCoeffs

/-! The two surviving orientations have a common descent obstruction. -/
open Finset Nat
namespace JSP546

theorem six_square {a d y : ℕ} (ha : 0 < a) (hd : 0 < d) (hc : a.Coprime d)
    (desc : ∀ q t r s : ℕ, 0 < t → q^2+t^2=r^2 → q^2+6*t^2=s^2 → False) :
    ∏ i ∈ range 6, (a+i*d) ≠ y^2 := by
  intro eq
  obtain ⟨c,x,h,he,hn⟩ := short_square_coeffs ha hd hc (by decide) (by decide) eq
  have hpos (i : ℕ) (hi : i < 6) : 0 < x i := by
    by_contra! he'
    have hm := (h i hi).2
    rw [Nat.eq_zero_of_le_zero he', zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero] at hm
    omega
  have hg := SmallSquare.classify6 hc h he hn
  have g0 := (h 0 (by decide)).2
  have g1 := (h 1 (by decide)).2
  have g2 := (h 2 (by decide)).2
  have g3 := (h 3 (by decide)).2
  have g4 := (h 4 (by decide)).2
  have g5 := (h 5 (by decide)).2
  rcases hg with ⟨h0,h1,h2,h3,h4,h5⟩|⟨h0,h1,h2,h3,h4,h5⟩
  · rw [h0] at g0
    rw [h1] at g1
    rw [h3] at g3
    rw [h5] at g5
    refine desc (x 5) (2*x 0) (x 3) (x 1) (Nat.mul_pos (by decide) (hpos 0 (by decide))) ?_ ?_
    · linarith only [g0,g3,g5]
    · linarith only [g0,g1,g5]
  · rw [h5] at g5
    rw [h4] at g4
    rw [h2] at g2
    rw [h0] at g0
    refine desc (x 0) (2*x 5) (x 2) (x 4) (Nat.mul_pos (by decide) (hpos 5 (by decide))) ?_ ?_
    · linarith only [g5,g2,g0]
    · linarith only [g5,g4,g0]

#print axioms six_square

theorem seven_square {a d y : ℕ} (ha : 0 < a) (hd : 0 < d) (hc : a.Coprime d)
    (desc : ∀ q t r s : ℕ, 0 < t → q^2+t^2=r^2 → q^2+6*t^2=s^2 → False) :
    ∏ i ∈ range 7, (a+i*d) ≠ y^2 := by
  intro eq
  obtain ⟨c,x,h,he,hn⟩ := short_square_coeffs ha hd hc (by decide) (by decide) eq
  have hpos (i : ℕ) (hi : i < 7) : 0 < x i := by
    by_contra! he'
    have hm := (h i hi).2
    rw [Nat.eq_zero_of_le_zero he', zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero] at hm
    omega
  have hg := SmallSquare.classify7 hc h he hn
  have g0 := (h 0 (by decide)).2
  have g1 := (h 1 (by decide)).2
  have g2 := (h 2 (by decide)).2
  have g4 := (h 4 (by decide)).2
  have g5 := (h 5 (by decide)).2
  have g6 := (h 6 (by decide)).2
  rcases hg with ⟨h0,h1,h2,h3,h4,h5,h6⟩|⟨h0,h1,h2,h3,h4,h5,h6⟩
  · rw [h0] at g0
    rw [h2] at g2
    rw [h4] at g4
    rw [h5] at g5
    refine desc (2*x 5) (x 0) (x 4) (2*x 2) (hpos 0 (by decide)) ?_ ?_
    · linarith only [g0,g4,g5]
    · linarith only [g0,g2,g5]
  · rw [h6] at g6
    rw [h4] at g4
    rw [h2] at g2
    rw [h1] at g1
    refine desc (2*x 1) (x 6) (x 2) (2*x 4) (hpos 6 (by decide)) ?_ ?_
    · linarith only [g6,g2,g1]
    · linarith only [g6,g4,g1]

#print axioms seven_square

end JSP546
