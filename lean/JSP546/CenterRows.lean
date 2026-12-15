import JSP546.Force
import Mathlib.Tactic.IntervalCases

namespace JSP546.Center
open Force (obs)

def pick (b h p z : ℕ) : ℕ :=
  if obs p z b = 0 then obs p z (b+h) else obs p z b

def test (b h p z : ℕ) : Bool :=
  (pick b h p z == 0) || (List.range 11).all fun i =>
    obs p z (b+i*h) == 0 || obs p z (b+i*h) == pick b h p z

def checks (b h p : ℕ) : Bool :=
  decide (p.Prime ∧ 2 ∣ p-1) && (List.range p).all fun z => !test b h p z

def valid (b h : ℕ) : List ℕ → Bool
  | [] => true
  | p::ps => checks b h p && decide (p.Coprime ps.prod) && valid b h ps

set_option maxHeartbeats 14000000
set_option maxRecDepth 8000

private def packet_1_1 : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 53, 59, 71, 73, 79, 83, 89, 97, 103, 107, 109, 113, 137, 149, 151, 157]
private theorem checked_1_1 :
    valid 1 1 packet_1_1 = true ∧ 2^151 ≤ packet_1_1.prod := by decide +kernel

private def packet_2_1 : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]
private theorem checked_2_1 :
    valid 2 1 packet_2_1 = true ∧ 2^151 ≤ packet_2_1.prod := by decide +kernel

private def packet_3_1 : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 107, 109, 113, 127]
private theorem checked_3_1 :
    valid 3 1 packet_3_1 = true ∧ 2^151 ≤ packet_3_1.prod := by decide +kernel

private def packet_4_1 : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 97, 101, 103, 107, 109, 113, 127, 137]
private theorem checked_4_1 :
    valid 4 1 packet_4_1 = true ∧ 2^151 ≤ packet_4_1.prod := by decide +kernel

private def packet_5_1 : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 127, 137, 139]
private theorem checked_5_1 :
    valid 5 1 packet_5_1 = true ∧ 2^151 ≤ packet_5_1.prod := by decide +kernel

private def packet_6_1 : List ℕ := [5, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 97, 101, 103, 107, 109, 113, 127, 137]
private theorem checked_6_1 :
    valid 6 1 packet_6_1 = true ∧ 2^151 ≤ packet_6_1.prod := by decide +kernel

private def packet_7_1 : List ℕ := [5, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 67, 71, 73, 79, 83, 97, 107, 109, 113, 127, 137, 139, 157]
private theorem checked_7_1 :
    valid 7 1 packet_7_1 = true ∧ 2^151 ≤ packet_7_1.prod := by decide +kernel

private def packet_8_1 : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 61, 67, 71, 73, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131]
private theorem checked_8_1 :
    valid 8 1 packet_8_1 = true ∧ 2^151 ≤ packet_8_1.prod := by decide +kernel

private def packet_9_1 : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 67, 71, 73, 83, 89, 97, 101, 109, 113, 127, 131, 137, 139]
private theorem checked_9_1 :
    valid 9 1 packet_9_1 = true ∧ 2^151 ≤ packet_9_1.prod := by decide +kernel

private def packet_10_1 : List ℕ := [7, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 89, 97, 101, 107, 109, 113, 127, 131, 139, 149]
private theorem checked_10_1 :
    valid 10 1 packet_10_1 = true ∧ 2^151 ≤ packet_10_1.prod := by decide +kernel

private def packet_11_1 : List ℕ := [5, 7, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 83, 89, 97, 101, 107, 113, 127, 131, 139, 151]
private theorem checked_11_1 :
    valid 11 1 packet_11_1 = true ∧ 2^151 ≤ packet_11_1.prod := by decide +kernel

private def packet_12_1 : List ℕ := [5, 7, 11, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 101, 107, 109, 113, 127, 131, 139, 149]
private theorem checked_12_1 :
    valid 12 1 packet_12_1 = true ∧ 2^151 ≤ packet_12_1.prod := by decide +kernel

private def packet_1_2 : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 97, 101, 103, 107, 109, 113, 127]
private theorem checked_1_2 :
    valid 1 2 packet_1_2 = true ∧ 2^151 ≤ packet_1_2.prod := by decide +kernel

theorem rows {b h : ℕ} (hb : (1≤b ∧ b≤12 ∧ h=1) ∨ (b=1 ∧ h=2)) :
    ∃ P : List ℕ, valid b h P = true ∧ 2^151 ≤ P.prod := by
  rcases hb with ⟨h₁,h₂,rfl⟩|⟨rfl,rfl⟩
  · interval_cases b
    · exact ⟨_,checked_1_1⟩
    · exact ⟨_,checked_2_1⟩
    · exact ⟨_,checked_3_1⟩
    · exact ⟨_,checked_4_1⟩
    · exact ⟨_,checked_5_1⟩
    · exact ⟨_,checked_6_1⟩
    · exact ⟨_,checked_7_1⟩
    · exact ⟨_,checked_8_1⟩
    · exact ⟨_,checked_9_1⟩
    · exact ⟨_,checked_10_1⟩
    · exact ⟨_,checked_11_1⟩
    · exact ⟨_,checked_12_1⟩
  · exact ⟨_,checked_1_2⟩

#print axioms rows
end JSP546.Center
