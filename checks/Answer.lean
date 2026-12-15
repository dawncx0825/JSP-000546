/-
The problem predicate below is adapted from FormalConjectures/ErdosProblems/672.lean.
Copyright 2025 The Formal Conjectures Authors. Apache License 2.0.
For the license see ../lean/Erdos672/LICENSE. Changes include expansion
of the bounded quantifiers and a new proof of the negative answer.
-/
import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import JSP546.Erdos672

/-! Answer to the question in FormalConjectures/ErdosProblems/672.lean.
Source revision 3bc39c3ca064f803f3c959ece04039846e6b3b33.
The bounded quantifiers are expanded. The question file with its placeholders
is not imported. The set predicate is imported from the unchanged AP file. -/

namespace Erdos672
open Finset

def Erdos672With (k l : ℕ) : Prop :=
  ∀ (s : Finset ℕ), s.card = k → ∀ (n : ℕ), n > 0 → ∀ (d : ℕ), d > 0 → n.gcd d = 1 →
    Set.IsAPOfLengthWith s k n d → ∀ q, ∏ i ∈ s, i ≠ q ^ l

theorem all_lengths {k l : ℕ} (hk : k ≥ 4) (hl : l > 1) : Erdos672With k l := by
  intro s _ n hn d hd hc hap q
  have hs : s = (range k).image (fun j => n + j*d) := by
    ext x
    change x ∈ (s : Set ℕ) ↔ _
    rw [hap.2]
    simp
  have hi : Set.InjOn (fun j : ℕ => n + j*d) ↑(range k) := by
    intro i _ j _ e
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel e)
  rw [hs, prod_image hi]
  exact JSP546.erdos_672 hn hd hc hk hl q

theorem negative_answer :
    ¬ (∃ k : ℕ, k ≥ 4 ∧ ∃ l : ℕ, l > 1 ∧ ¬ Erdos672With k l) := by
  rintro ⟨k,hk,l,hl,h⟩
  exact h (all_lengths hk hl)

#print axioms all_lengths
#print axioms negative_answer
end Erdos672
