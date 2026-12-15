import JSP546.GridDescent

/-! Simultaneous square exclusions for progressions with 12 through 19 terms. -/
namespace JSP546.Grid

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000

private theorem row_12 : check 22 132 154 [3, 8, 7]
    [1, 2, 11, 22] [1, 2, 3, 4, 6, 11, 12, 22, 33, 44, 66, 132] [1, 2, 7, 11, 14, 22, 77, 154] = true := by
  decide +kernel

/-- Positions 3, 7, 9 with squarefree kernel 77. -/
theorem case_12 (q t r s : ℕ) (ht : 0<t) (h1 : q^2+22*t^2=r^2)
    (h2 : q^2+154*t^2=s^2) : False := by
  apply descent (by decide) (by decide) (by decide) row_12 _ q t r s ht h1 h2
  intro x y z w h h'
  have hq := pair_sq_mod x
  have ht' := pair_sq_mod y
  have hr := pair_sq_mod z
  have hs := pair_sq_mod w
  omega

#print axioms case_12

private theorem row_13 : check 7 147 154 [3, 8, 7]
    [1, 7] [1, 3, 7, 21, 49, 147] [1, 2, 7, 11, 14, 22, 77, 154] = true := by
  decide +kernel

/-- Positions 4, 11, 12 with squarefree kernel 231. -/
theorem case_13 (q t r s : ℕ) (ht : 0<t) (h1 : q^2+7*t^2=r^2)
    (h2 : q^2+154*t^2=s^2) : False := by
  apply descent (by decide) (by decide) (by decide) row_13 _ q t r s ht h1 h2
  intro x y z w h h'
  have hq := pair_sq_mod x
  have ht' := pair_sq_mod y
  have hr := pair_sq_mod z
  have hs := pair_sq_mod w
  omega

#print axioms case_13

private theorem row_14 : check 39 143 182 [3, 8, 7, 11]
    [1, 3, 13, 39] [1, 11, 13, 143] [1, 2, 7, 13, 14, 26, 91, 182] = true := by
  decide +kernel

/-- Positions 3, 7, 11 with squarefree kernel 3003. -/
theorem case_14 (q t r s : ℕ) (ht : 0<t) (h1 : q^2+39*t^2=r^2)
    (h2 : q^2+182*t^2=s^2) : False := by
  apply descent (by decide) (by decide) (by decide) row_14 _ q t r s ht h1 h2
  intro x y z w h h'
  have hq := pair_sq_mod x
  have ht' := pair_sq_mod y
  have hr := pair_sq_mod z
  have hs := pair_sq_mod w
  omega

#print axioms case_14

private theorem row_15 : check 3 195 198 [3, 8, 5]
    [1, 3] [1, 3, 5, 13, 15, 39, 65, 195] [1, 2, 3, 6, 9, 11, 18, 22, 33, 66, 99, 198] = true := by
  decide +kernel

/-- Positions 1, 11, 13 with squarefree kernel 858. -/
theorem case_15 (q t r s : ℕ) (ht : 0<t) (h1 : q^2+3*t^2=r^2)
    (h2 : q^2+198*t^2=s^2) : False := by
  apply descent (by decide) (by decide) (by decide) row_15 _ q t r s ht h1 h2
  intro x y z w h h'
  have hq := pair_sq_mod x
  have ht' := pair_sq_mod y
  have hr := pair_sq_mod z
  have hs := pair_sq_mod w
  omega

#print axioms case_15

private theorem row_16 : check 33 45 78 [3, 8, 5]
    [1, 3, 11, 33] [1, 3, 5, 9, 15, 45] [1, 2, 3, 6, 13, 26, 39, 78] = true := by
  decide +kernel

/-- Positions 11, 13, 15 with squarefree kernel 1430. -/
theorem case_16 (q t r s : ℕ) (ht : 0<t) (h1 : q^2+33*t^2=r^2)
    (h2 : q^2+78*t^2=s^2) : False := by
  apply descent (by decide) (by decide) (by decide) row_16 _ q t r s ht h1 h2
  intro x y z w h h'
  have hq := pair_sq_mod x
  have ht' := pair_sq_mod y
  have hr := pair_sq_mod z
  have hs := pair_sq_mod w
  omega

#print axioms case_16

/-- Positions 11, 13, 15 with squarefree kernel 1430. -/
theorem case_17 (q t r s : ℕ) (ht : 0<t) (h1 : q^2+33*t^2=r^2)
    (h2 : q^2+78*t^2=s^2) : False := by
  exact case_16 q t r s ht h1 h2

#print axioms case_17

private theorem row_18 : check 195 663 858 [3, 8, 5, 11, 13]
    [1, 3, 5, 13, 15, 39, 65, 195] [1, 3, 13, 17, 39, 51, 221, 663] [1, 2, 3, 6, 11, 13, 22, 26, 33, 39, 66, 78, 143, 286, 429, 858] = true := by
  decide +kernel

/-- Positions 5, 11, 17 with squarefree kernel 24310. -/
theorem case_18 (q t r s : ℕ) (ht : 0<t) (h1 : q^2+195*t^2=r^2)
    (h2 : q^2+858*t^2=s^2) : False := by
  apply descent (by decide) (by decide) (by decide) row_18 _ q t r s ht h1 h2
  intro x y z w h h'
  have hq := pair_sq_mod x
  have ht' := pair_sq_mod y
  have hr := pair_sq_mod z
  have hs := pair_sq_mod w
  omega

#print axioms case_18

private theorem row_19 : check 220 170 390 [3, 8, 5, 11]
    [1, 2, 4, 5, 10, 11, 20, 22, 44, 55, 110, 220] [1, 2, 5, 10, 17, 34, 85, 170] [1, 2, 3, 5, 6, 10, 13, 15, 26, 30, 39, 65, 78, 130, 195, 390] = true := by
  decide +kernel

/-- Positions 11, 13, 17 with squarefree kernel 12155. -/
theorem case_19 (q t r s : ℕ) (ht : 0<t) (h1 : q^2+220*t^2=r^2)
    (h2 : q^2+390*t^2=s^2) : False := by
  apply descent (by decide) (by decide) (by decide) row_19 _ q t r s ht h1 h2
  intro x y z w h h'
  have hq := pair_sq_mod x
  have ht' := pair_sq_mod y
  have hr := pair_sq_mod z
  have hs := pair_sq_mod w
  omega

#print axioms case_19

end JSP546.Grid
