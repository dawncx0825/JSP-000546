import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic

namespace JSP546
open Finset

private def units210 (m : ℕ) := Nat.count (fun x => Nat.Coprime x 210) m

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3000 in
private theorem block : units210 210 = 48 := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3000 in
private theorem firstBlock : Nat.count Nat.Prime 210 ≤ 49 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 3000 in
private theorem remainder : ∀ r : Fin 210, 4 * units210 r.val ≤ r.val + 2 := by
  decide +kernel

private theorem period (n : ℕ) : units210 (210+n) = 48 + units210 n := by
  unfold units210
  rw [Nat.count_add]
  simp only [Nat.coprime_self_add_left]
  rw [show Nat.count (fun x => Nat.Coprime x 210) 210 = 48 from block]

private theorem unit_bound (n : ℕ) : 4 * units210 n ≤ n + 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 210
    · exact remainder ⟨n,hn⟩
    have hh := ih (n-210) (by omega)
    have hw := period (n-210)
    rw [Nat.add_sub_of_le (by omega : 210 ≤ n)] at hw
    omega

private theorem large_prime (p : ℕ) (hp : Nat.Prime p) (h : 7 < p) :
    Nat.Coprime p 210 := by
  apply hp.coprime_iff_not_dvd.mpr
  rw [show 210 = (2*3)*(5*7) by rfl, hp.dvd_mul, hp.dvd_mul, hp.dvd_mul]
  rintro ((h2|h3)|(h5|h7))
  · exact (by omega : ¬ p ≤ 2) (Nat.le_of_dvd (by decide) h2)
  · exact (by omega : ¬ p ≤ 3) (Nat.le_of_dvd (by decide) h3)
  · exact (by omega : ¬ p ≤ 5) (Nat.le_of_dvd (by decide) h5)
  · exact (by omega : ¬ p ≤ 7) (Nat.le_of_dvd (by decide) h7)

private theorem count_small (n : ℕ) :
    Nat.count Nat.Prime n ≤ 4 + units210 n := by
  unfold units210
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  let s : Finset ℕ := {2,3,5,7}
  have h : (range n).filter Nat.Prime ⊆ s ∪ (range n).filter (fun x => Nat.Coprime x 210) := by
    intro p hp
    obtain ⟨hn,hp⟩ := mem_filter.mp hp
    apply mem_union.mpr
    by_cases h7 : 7 < p
    · exact Or.inr (mem_filter.mpr ⟨hn,large_prime p hp h7⟩)
    left
    have hh : ∀ t : Fin 8, Nat.Prime t.val → t.val ∈ ({2,3,5,7} : Finset ℕ) := by decide
    exact hh ⟨p,by omega⟩ hp
  have hs : s.card = 4 := by decide
  exact le_trans (card_le_card h) ((card_union_le _ _).trans (by rw [hs]))

private theorem count_large (n : ℕ) : Nat.count Nat.Prime (210+n) ≤ 49 + units210 n := by
  rw [Nat.count_add]
  apply Nat.add_le_add firstBlock
  unfold units210
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  apply card_le_card
  intro p hp
  obtain ⟨hn,hp⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hn,Nat.coprime_self_add_left.mp (large_prime (210+p) hp (by omega))⟩

theorem pi_three (n : ℕ) (hn : 34 ≤ n) :
    3 * ((range (2*n+1)).filter Nat.Prime).card < 2*n := by
  rw [← Nat.count_eq_card_filter_range]
  have h1 := count_small (2*n+1)
  have h2 := unit_bound (2*n+1)
  omega

theorem pi_two (n : ℕ) (hn : 100 ≤ n) :
    2 * ((range (2*n+1)).filter Nat.Prime).card < n := by
  rw [← Nat.count_eq_card_filter_range]
  by_cases hs : 2*n+1 ≤ 210
  · have hh := (Nat.count_monotone Nat.Prime hs).trans firstBlock
    omega
  have hh := count_large (2*n+1-210)
  rw [Nat.add_sub_of_le (by omega : 210 ≤ 2*n+1)] at hh
  have hh' := unit_bound (2*n+1-210)
  omega

#print axioms pi_three
#print axioms pi_two
end JSP546
