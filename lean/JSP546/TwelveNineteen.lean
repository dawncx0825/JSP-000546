import JSP546.TightSieve
import JSP546.GridCases
import JSP546.Tight12
import JSP546.Tight13
import JSP546.Tight14
import JSP546.Tight15
import JSP546.Tight16
import JSP546.Tight17
import JSP546.Tight18
import JSP546.Tight19

/-! Elimination of the surviving square profiles using the grid descents. -/
namespace JSP546
open Nat Finset

private theorem tight_term {a d k : ℕ} {c x : ℕ → ℕ} {p : List ℕ}
    (h : Tight.Data a d k c x) (he : (List.range k).map c = p) (i : ℕ) (hi : i < k) :
    a+i*d = p[i]?.getD 0 * (x i)^2 := by
  rw [← he,List.getElem?_eq_getElem (by simpa using hi)]
  simpa using (h i hi).2

theorem square_12 {a d y : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d) :
    ∏ i ∈ range 12, (a+i*d) ≠ y^2 := by
  intro eq
  obtain ⟨c,x,h,he,hn⟩ := tight_square_coeffs ha hd hc (by decide) eq
  have hpos (i : ℕ) (hi : i < 12) : 0 < x i := by
    by_contra! he'
    have hm := (h i hi).2
    rw [Nat.eq_zero_of_le_zero he', zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero] at hm
    omega
  rcases Tight.sound (by decide) hc h he hn Tight.check12 with hg|hg
  · have g0 : a+0*d = 77*(x 0)^2 := tight_term h hg 0 (by decide)
    have g3 : a+3*d = 3*(x 3)^2 := tight_term h hg 3 (by decide)
    have g7 : a+7*d = 7*(x 7)^2 := tight_term h hg 7 (by decide)
    have g9 : a+9*d = 1*(x 9)^2 := tight_term h hg 9 (by decide)
    refine Grid.case_12 (1*x 9) (1*x 0) (3*x 7) (3*x 3) (Nat.mul_pos (by decide) (hpos 0 (by decide))) ?_ ?_
    · linarith only [g0,g7,g9]
    · linarith only [g0,g3,g9]
  · have g11 : a+11*d = 77*(x 11)^2 := tight_term h hg 11 (by decide)
    have g8 : a+8*d = 3*(x 8)^2 := tight_term h hg 8 (by decide)
    have g4 : a+4*d = 7*(x 4)^2 := tight_term h hg 4 (by decide)
    have g2 : a+2*d = 1*(x 2)^2 := tight_term h hg 2 (by decide)
    refine Grid.case_12 (1*x 2) (1*x 11) (3*x 4) (3*x 8) (Nat.mul_pos (by decide) (hpos 11 (by decide))) ?_ ?_
    · linarith only [g11,g4,g2]
    · linarith only [g11,g8,g2]

#print axioms square_12

theorem square_13 {a d y : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d) :
    ∏ i ∈ range 13, (a+i*d) ≠ y^2 := by
  intro eq
  obtain ⟨c,x,h,he,hn⟩ := tight_square_coeffs ha hd hc (by decide) eq
  have hpos (i : ℕ) (hi : i < 13) : 0 < x i := by
    by_contra! he'
    have hm := (h i hi).2
    rw [Nat.eq_zero_of_le_zero he', zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero] at hm
    omega
  rcases Tight.sound (by decide) hc h he hn Tight.check13 with hg|hg
  · have g0 : a+0*d = 231*(x 0)^2 := tight_term h hg 0 (by decide)
    have g4 : a+4*d = 1*(x 4)^2 := tight_term h hg 4 (by decide)
    have g11 : a+11*d = 11*(x 11)^2 := tight_term h hg 11 (by decide)
    have g12 : a+12*d = 3*(x 12)^2 := tight_term h hg 12 (by decide)
    refine Grid.case_13 (1*x 12) (1*x 0) (2*x 11) (1*x 4) (Nat.mul_pos (by decide) (hpos 0 (by decide))) ?_ ?_
    · linarith only [g0,g11,g12]
    · linarith only [g0,g4,g12]
  · have g12 : a+12*d = 231*(x 12)^2 := tight_term h hg 12 (by decide)
    have g8 : a+8*d = 1*(x 8)^2 := tight_term h hg 8 (by decide)
    have g1 : a+1*d = 11*(x 1)^2 := tight_term h hg 1 (by decide)
    have g0 : a+0*d = 3*(x 0)^2 := tight_term h hg 0 (by decide)
    refine Grid.case_13 (1*x 0) (1*x 12) (2*x 1) (1*x 8) (Nat.mul_pos (by decide) (hpos 12 (by decide))) ?_ ?_
    · linarith only [g12,g1,g0]
    · linarith only [g12,g8,g0]

#print axioms square_13

theorem square_14 {a d y : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d) :
    ∏ i ∈ range 14, (a+i*d) ≠ y^2 := by
  intro eq
  obtain ⟨c,x,h,he,hn⟩ := tight_square_coeffs ha hd hc (by decide) eq
  have hpos (i : ℕ) (hi : i < 14) : 0 < x i := by
    by_contra! he'
    have hm := (h i hi).2
    rw [Nat.eq_zero_of_le_zero he', zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero] at hm
    omega
  rcases Tight.sound (by decide) hc h he hn Tight.check14 with hg|hg
  · have g0 : a+0*d = 3003*(x 0)^2 := tight_term h hg 0 (by decide)
    have g3 : a+3*d = 3*(x 3)^2 := tight_term h hg 3 (by decide)
    have g7 : a+7*d = 7*(x 7)^2 := tight_term h hg 7 (by decide)
    have g11 : a+11*d = 11*(x 11)^2 := tight_term h hg 11 (by decide)
    refine Grid.case_14 (1*x 11) (2*x 0) (1*x 7) (1*x 3) (Nat.mul_pos (by decide) (hpos 0 (by decide))) ?_ ?_
    · linarith only [g0,g7,g11]
    · linarith only [g0,g3,g11]
  · have g13 : a+13*d = 3003*(x 13)^2 := tight_term h hg 13 (by decide)
    have g10 : a+10*d = 3*(x 10)^2 := tight_term h hg 10 (by decide)
    have g6 : a+6*d = 7*(x 6)^2 := tight_term h hg 6 (by decide)
    have g2 : a+2*d = 11*(x 2)^2 := tight_term h hg 2 (by decide)
    refine Grid.case_14 (1*x 2) (2*x 13) (1*x 6) (1*x 10) (Nat.mul_pos (by decide) (hpos 13 (by decide))) ?_ ?_
    · linarith only [g13,g6,g2]
    · linarith only [g13,g10,g2]

#print axioms square_14

theorem square_15 {a d y : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d) :
    ∏ i ∈ range 15, (a+i*d) ≠ y^2 := by
  intro eq
  obtain ⟨c,x,h,he,hn⟩ := tight_square_coeffs ha hd hc (by decide) eq
  have hpos (i : ℕ) (hi : i < 15) : 0 < x i := by
    by_contra! he'
    have hm := (h i hi).2
    rw [Nat.eq_zero_of_le_zero he', zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero] at hm
    omega
  rcases Tight.sound (by decide) hc h he hn Tight.check15 with hg|hg
  · have g0 : a+0*d = 858*(x 0)^2 := tight_term h hg 0 (by decide)
    have g1 : a+1*d = 1*(x 1)^2 := tight_term h hg 1 (by decide)
    have g11 : a+11*d = 11*(x 11)^2 := tight_term h hg 11 (by decide)
    have g13 : a+13*d = 13*(x 13)^2 := tight_term h hg 13 (by decide)
    refine Grid.case_15 (1*x 13) (2*x 0) (1*x 11) (1*x 1) (Nat.mul_pos (by decide) (hpos 0 (by decide))) ?_ ?_
    · linarith only [g0,g11,g13]
    · linarith only [g0,g1,g13]
  · have g14 : a+14*d = 858*(x 14)^2 := tight_term h hg 14 (by decide)
    have g13 : a+13*d = 1*(x 13)^2 := tight_term h hg 13 (by decide)
    have g3 : a+3*d = 11*(x 3)^2 := tight_term h hg 3 (by decide)
    have g1 : a+1*d = 13*(x 1)^2 := tight_term h hg 1 (by decide)
    refine Grid.case_15 (1*x 1) (2*x 14) (1*x 3) (1*x 13) (Nat.mul_pos (by decide) (hpos 14 (by decide))) ?_ ?_
    · linarith only [g14,g3,g1]
    · linarith only [g14,g13,g1]

#print axioms square_15

theorem square_16 {a d y : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d) :
    ∏ i ∈ range 16, (a+i*d) ≠ y^2 := by
  intro eq
  obtain ⟨c,x,h,he,hn⟩ := tight_square_coeffs ha hd hc (by decide) eq
  have hpos (i : ℕ) (hi : i < 16) : 0 < x i := by
    by_contra! he'
    have hm := (h i hi).2
    rw [Nat.eq_zero_of_le_zero he', zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero] at hm
    omega
  rcases Tight.sound (by decide) hc h he hn Tight.check16 with hg|hg
  · have g0 : a+0*d = 1430*(x 0)^2 := tight_term h hg 0 (by decide)
    have g11 : a+11*d = 11*(x 11)^2 := tight_term h hg 11 (by decide)
    have g13 : a+13*d = 13*(x 13)^2 := tight_term h hg 13 (by decide)
    have g15 : a+15*d = 15*(x 15)^2 := tight_term h hg 15 (by decide)
    refine Grid.case_16 (3*x 15) (2*x 0) (3*x 13) (3*x 11) (Nat.mul_pos (by decide) (hpos 0 (by decide))) ?_ ?_
    · linarith only [g0,g13,g15]
    · linarith only [g0,g11,g15]
  · have g15 : a+15*d = 1430*(x 15)^2 := tight_term h hg 15 (by decide)
    have g4 : a+4*d = 11*(x 4)^2 := tight_term h hg 4 (by decide)
    have g2 : a+2*d = 13*(x 2)^2 := tight_term h hg 2 (by decide)
    have g0 : a+0*d = 15*(x 0)^2 := tight_term h hg 0 (by decide)
    refine Grid.case_16 (3*x 0) (2*x 15) (3*x 2) (3*x 4) (Nat.mul_pos (by decide) (hpos 15 (by decide))) ?_ ?_
    · linarith only [g15,g2,g0]
    · linarith only [g15,g4,g0]

#print axioms square_16

theorem square_17 {a d y : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d) :
    ∏ i ∈ range 17, (a+i*d) ≠ y^2 := by
  intro eq
  obtain ⟨c,x,h,he,hn⟩ := tight_square_coeffs ha hd hc (by decide) eq
  have hpos (i : ℕ) (hi : i < 17) : 0 < x i := by
    by_contra! he'
    have hm := (h i hi).2
    rw [Nat.eq_zero_of_le_zero he', zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero] at hm
    omega
  rcases Tight.sound (by decide) hc h he hn Tight.check17 with hg|hg
  · have g0 : a+0*d = 1430*(x 0)^2 := tight_term h hg 0 (by decide)
    have g11 : a+11*d = 11*(x 11)^2 := tight_term h hg 11 (by decide)
    have g13 : a+13*d = 13*(x 13)^2 := tight_term h hg 13 (by decide)
    have g15 : a+15*d = 15*(x 15)^2 := tight_term h hg 15 (by decide)
    refine Grid.case_17 (3*x 15) (2*x 0) (3*x 13) (3*x 11) (Nat.mul_pos (by decide) (hpos 0 (by decide))) ?_ ?_
    · linarith only [g0,g13,g15]
    · linarith only [g0,g11,g15]
  · have g16 : a+16*d = 1430*(x 16)^2 := tight_term h hg 16 (by decide)
    have g5 : a+5*d = 11*(x 5)^2 := tight_term h hg 5 (by decide)
    have g3 : a+3*d = 13*(x 3)^2 := tight_term h hg 3 (by decide)
    have g1 : a+1*d = 15*(x 1)^2 := tight_term h hg 1 (by decide)
    refine Grid.case_17 (3*x 1) (2*x 16) (3*x 3) (3*x 5) (Nat.mul_pos (by decide) (hpos 16 (by decide))) ?_ ?_
    · linarith only [g16,g3,g1]
    · linarith only [g16,g5,g1]

#print axioms square_17

theorem square_18 {a d y : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d) :
    ∏ i ∈ range 18, (a+i*d) ≠ y^2 := by
  intro eq
  obtain ⟨c,x,h,he,hn⟩ := tight_square_coeffs ha hd hc (by decide) eq
  have hpos (i : ℕ) (hi : i < 18) : 0 < x i := by
    by_contra! he'
    have hm := (h i hi).2
    rw [Nat.eq_zero_of_le_zero he', zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero] at hm
    omega
  rcases Tight.sound (by decide) hc h he hn Tight.check18 with hg|hg
  · have g0 : a+0*d = 24310*(x 0)^2 := tight_term h hg 0 (by decide)
    have g5 : a+5*d = 5*(x 5)^2 := tight_term h hg 5 (by decide)
    have g11 : a+11*d = 11*(x 11)^2 := tight_term h hg 11 (by decide)
    have g17 : a+17*d = 17*(x 17)^2 := tight_term h hg 17 (by decide)
    refine Grid.case_18 (1*x 17) (2*x 0) (1*x 11) (1*x 5) (Nat.mul_pos (by decide) (hpos 0 (by decide))) ?_ ?_
    · linarith only [g0,g11,g17]
    · linarith only [g0,g5,g17]
  · have g17 : a+17*d = 24310*(x 17)^2 := tight_term h hg 17 (by decide)
    have g12 : a+12*d = 5*(x 12)^2 := tight_term h hg 12 (by decide)
    have g6 : a+6*d = 11*(x 6)^2 := tight_term h hg 6 (by decide)
    have g0 : a+0*d = 17*(x 0)^2 := tight_term h hg 0 (by decide)
    refine Grid.case_18 (1*x 0) (2*x 17) (1*x 6) (1*x 12) (Nat.mul_pos (by decide) (hpos 17 (by decide))) ?_ ?_
    · linarith only [g17,g6,g0]
    · linarith only [g17,g12,g0]

#print axioms square_18

theorem square_19 {a d y : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d) :
    ∏ i ∈ range 19, (a+i*d) ≠ y^2 := by
  intro eq
  obtain ⟨c,x,h,he,hn⟩ := tight_square_coeffs ha hd hc (by decide) eq
  have hpos (i : ℕ) (hi : i < 19) : 0 < x i := by
    by_contra! he'
    have hm := (h i hi).2
    rw [Nat.eq_zero_of_le_zero he', zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero] at hm
    omega
  rcases Tight.sound (by decide) hc h he hn Tight.check19 with hg|hg
  · have g0 : a+0*d = 12155*(x 0)^2 := tight_term h hg 0 (by decide)
    have g11 : a+11*d = 11*(x 11)^2 := tight_term h hg 11 (by decide)
    have g13 : a+13*d = 13*(x 13)^2 := tight_term h hg 13 (by decide)
    have g17 : a+17*d = 17*(x 17)^2 := tight_term h hg 17 (by decide)
    refine Grid.case_19 (1*x 17) (1*x 0) (1*x 13) (1*x 11) (Nat.mul_pos (by decide) (hpos 0 (by decide))) ?_ ?_
    · linarith only [g0,g13,g17]
    · linarith only [g0,g11,g17]
  · have g18 : a+18*d = 12155*(x 18)^2 := tight_term h hg 18 (by decide)
    have g7 : a+7*d = 11*(x 7)^2 := tight_term h hg 7 (by decide)
    have g5 : a+5*d = 13*(x 5)^2 := tight_term h hg 5 (by decide)
    have g1 : a+1*d = 17*(x 1)^2 := tight_term h hg 1 (by decide)
    refine Grid.case_19 (1*x 1) (1*x 18) (1*x 5) (1*x 7) (Nat.mul_pos (by decide) (hpos 18 (by decide))) ?_ ?_
    · linarith only [g18,g5,g1]
    · linarith only [g18,g7,g1]

#print axioms square_19

end JSP546
