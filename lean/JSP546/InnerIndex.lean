import JSP546.FourLocal

namespace JSP546
namespace Inner

private theorem apart {a d : ℕ} (hc : a.Coprime d) (p i j : ℕ) (h : ¬p∣j-i) :
    ¬p∣a+i*d ∨ ¬p∣a+j*d := by
  by_cases hi : p∣a+i*d
  · exact Or.inr fun hj => h (common_dvd_gap hc hj hi)
  · exact Or.inl hi

set_option maxHeartbeats 1000000 in
theorem inner_index {a d n : ℕ} (hc : a.Coprime d) (hn : 5 ≤ n) (hn' : n ≤ 8) :
    ∃ i : ℕ, 1≤ i ∧ i<n ∧ ¬2∣a+i*d ∧ ¬3∣a+i*d ∧
      (¬5∣a+i*d ∨ (i<5 ∧ n< i+5)) ∧ (¬7∣a+i*d ∨ (i<7 ∧ n< i+7)) := by
  by_contra! h
  have h1 := h 1 (by decide) (by omega)
  have h2 := h 2 (by decide) (by omega)
  have h3 := h 3 (by decide) (by omega)
  have h4 := h 4 (by decide) (by omega)
  by_cases hodd : 2 ∣ a
  · have hod : ¬ 2∣d := by
      intro he
      have := Nat.dvd_gcd hodd he
      rw [hc.gcd_eq_one] at this
      grind only
    have h13 := apart hc 3 1 3 (by decide)
    by_cases hn5 : n=5
    · grind only
    have h5 := h 5 (by decide) (by omega)
    have h15 := apart hc 3 1 5 (by decide)
    have h35 := apart hc 3 3 5 (by decide)
    have g13 := apart hc 5 1 3 (by decide)
    have g15 := apart hc 5 1 5 (by decide)
    have g35 := apart hc 5 3 5 (by decide)
    by_cases hn8 : n=8
    · have h7 := h 7 (by decide) (by omega)
      have h37 := apart hc 3 3 7 (by decide)
      have h57 := apart hc 3 5 7 (by decide)
      have g17 := apart hc 5 1 7 (by decide)
      have g37 := apart hc 5 3 7 (by decide)
      have g57 := apart hc 5 5 7 (by decide)
      have e17 := apart hc 7 1 7 (by decide)
      clear h2 h4
      grind only
    · clear h2 h4
      grind only
  · have h24 := apart hc 3 2 4 (by decide)
    by_cases hn6 : n≤6
    · grind only
    have h6 := h 6 (by decide) (by omega)
    have h26 := apart hc 3 2 6 (by decide)
    have h46 := apart hc 3 4 6 (by decide)
    have g24 := apart hc 5 2 4 (by decide)
    have g26 := apart hc 5 2 6 (by decide)
    have g46 := apart hc 5 4 6 (by decide)
    clear h1 h3
    grind only

theorem inner_full {a d n y l i : ℕ} (ha : 0<a) (hc : a.Coprime d) (hn : n≤8)
    (eq : block a d n = y^l) (hi : i<n) (h2 : ¬2∣a+i*d) (h3 : ¬3∣a+i*d)
    (h5 : ¬5∣a+i*d ∨ (i<5 ∧ n< i+5)) (h7 : ¬7∣a+i*d ∨ (i<7 ∧ n< i+7)) :
    FullAway l 1 (a+i*d) := by
  intro p hp _ hdv
  have test : 9≤p ∨ p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by
    by_cases h : 9≤p
    · exact Or.inl h
    have hh : ∀ i : Fin 9, Nat.Prime i.val → i.val=2 ∨ i.val=3 ∨ i.val=5 ∨ i.val=7 := by decide
    exact Or.inr (hh ⟨p,by omega⟩ hp)
  rcases test with h|rfl|rfl|rfl|rfl
  · exact isolated_factor ha hc eq hi.le hp (by omega) (by omega) hdv
  · exact False.elim (h2 hdv)
  · exact False.elim (h3 hdv)
  · exact isolated_factor ha hc eq hi.le hp (by omega) (by omega) hdv
  · exact isolated_factor ha hc eq hi.le hp (by omega) (by omega) hdv

#print axioms inner_index
#print axioms inner_full
end Inner
end JSP546
