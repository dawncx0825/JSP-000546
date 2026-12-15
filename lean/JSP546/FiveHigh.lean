import JSP546.FiveSound
import JSP546.FiveHeight
namespace JSP546.FiveSieve
open FourSieve Finset
private theorem covered_prime {l : ℕ} (hl : 5 ≤ l) (hp : l.Prime) (h42 : l ≤ 42) :
    covered5 l = true := by
  have h : ∀ i : Fin 43, 5 ≤ i.val → Nat.Prime i.val →
      i.val = 5 ∨ i.val = 7 ∨ i.val = 11 ∨ i.val = 13 ∨ i.val = 17 ∨ i.val = 19 ∨
      i.val = 23 ∨ i.val = 29 ∨ i.val = 31 ∨ i.val = 37 ∨ i.val = 41 := by decide +kernel
  have hs := h ⟨l,by omega⟩ hl hp
  change l = 5 ∨ l = 7 ∨ l = 11 ∨ l = 13 ∨ l = 17 ∨ l = 19 ∨
    l = 23 ∨ l = 29 ∨ l = 31 ∨ l = 37 ∨ l = 41 at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cover5
  · exact cover7
  · exact cover11
  · exact cover13
  · exact cover17
  · exact cover19
  · exact cover23
  · exact cover29
  · exact cover31
  · exact cover37
  · exact cover41

private theorem pure_high {l a d : ℕ} {c x : ℕ → ℕ} (hl : 17 ≤ l) (ha : 0 < a)
    (hd : 0 < d) (hM : a+4*d < 4*bound l) (h : Data a d l c x) (hc2 : c 2 = 1) (hc3 : c 3 = 1) : False := by
  have h₂ := h 2 (by decide)
  have h₃ := h 3 (by decide)
  simp [hc2,hc3] at h₂ h₃
  rw [bound, ite_eq_right (by omega)] at hM
  have h17 : (x 2) < 17 := by
    by_contra! he
    have hpow := (Nat.pow_le_pow_right (by decide : 0 < 17) hl).trans
      (Nat.pow_le_pow_left he l)
    have : 4*2^67 < (17:ℕ)^17 := by decide
    omega
  have hcd : (x 2) < (x 3) := by
    by_contra! he
    have := Nat.pow_le_pow_left he l
    omega
  have hpow : 3*16^l ≤ 2*17^l := by
    rw [show l = 17+(l-17) by omega, pow_add, pow_add, ← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
  have hc := Nat.mul_le_mul_right ((x 2)^l) hpow
  have hu := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left
    (show 17*(x 2) ≤ 16*(x 3) by omega) l)
  rw [mul_pow,mul_pow] at hu
  have ht := Nat.mul_lt_mul_of_pos_left (show 2*(x 3)^l < 3*(x 2)^l by omega)
    (show 0 < (16:ℕ)^l by positivity)
  linarith only [hc, hu, ht]


theorem five_high_prime {a d l y : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hc : a.Coprime d) (hl : 5 ≤ l) (hp : l.Prime) : block a d 4 ≠ y^l := by
  intro eq
  obtain ⟨h42,hM,hD⟩ := five_height ha hd hc eq hl hp
  obtain ⟨J,x,hJ,hx⟩ := peak_coeffs ha hd hc (by omega) eq
  have hdata : Data a d l (row5 l (J 2) (J 3)) x := by
    intro i hi
    have h := hx i (by omega)
    have hpr : ((range (4+1)).filter Nat.Prime) = {2,3} := by decide
    rw [hpr] at h
    simpa only [row5,prod_insert (show (2:ℕ) ∉ ({3}:Finset ℕ) by decide),
      prod_singleton] using h
  have hh := covered_prime hl hp h42
  rw [covered5, List.all_eq_true] at hh
  have hh' := hh (J 2) (List.mem_range.mpr (Nat.lt_succ_of_le (hJ 2)))
  rw [List.all_eq_true] at hh'
  have hs := hh' (J 3) (List.mem_range.mpr (Nat.lt_succ_of_le (hJ 3)))
  simp only [Bool.or_eq_true,decide_eq_true_eq] at hs
  rcases hs with ⟨h,h2,h3⟩|h
  · exact pure_high h ha hd hM hdata h2 h3
  · exact sieve_contradiction ha hd (by omega) hc hdata hM hD h

#print axioms five_high_prime
end JSP546.FiveSieve
