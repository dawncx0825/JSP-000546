import JSP546.FourSound
import JSP546.FourCoeffs

/-! Four terms with odd prime exponent from five through forty-one. -/
namespace JSP546
open FourSieve

private theorem coeff_row {l c0 c1 c2 c3 : ℕ} (h : Coeff l c0 c1 c2 c3) :
    ∃ r < 5, ∃ s < 3, (⟨c0,c1,c2,c3⟩ : Quad) = row l r s := by
  obtain ⟨b0,b1,b2,b3,t0,t3,rfl,rfl,rfl,rfl,hb,ht⟩ := h
  rcases hb with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨4,by decide,2,by decide,rfl⟩
    · exact ⟨4,by decide,0,by decide,rfl⟩
    · exact ⟨4,by decide,1,by decide,rfl⟩
  · rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨0,by decide,2,by decide,rfl⟩
    · exact ⟨0,by decide,0,by decide,rfl⟩
    · exact ⟨0,by decide,1,by decide,rfl⟩
  · rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨2,by decide,2,by decide,rfl⟩
    · exact ⟨2,by decide,0,by decide,rfl⟩
    · exact ⟨2,by decide,1,by decide,rfl⟩
  · rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨1,by decide,2,by decide,rfl⟩
    · exact ⟨1,by decide,0,by decide,rfl⟩
    · exact ⟨1,by decide,1,by decide,rfl⟩
  · rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨3,by decide,2,by decide,rfl⟩
    · exact ⟨3,by decide,0,by decide,rfl⟩
    · exact ⟨3,by decide,1,by decide,rfl⟩

private theorem covered_prime {l : ℕ} (hl : 5 ≤ l) (hp : l.Prime) (h42 : l ≤ 42) :
    covered l = true := by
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

private theorem pure_high {l a d : ℕ} {x : Quad} (hl : 17 ≤ l) (ha : 0 < a)
    (hd : 0 < d) (hM : a+3*d < 3*bound l) (h : Data a d l (row l 4 2) x) : False := by
  have h₂ := h 2 (by decide)
  have h₃ := h 3 (by decide)
  simp [row, Quad.get] at h₂ h₃
  rw [bound, ite_eq_right (by omega)] at hM
  have h17 : x.c < 17 := by
    by_contra! he
    have hpow := (Nat.pow_le_pow_right (by decide : 0 < 17) hl).trans
      (Nat.pow_le_pow_left he l)
    have : 3*2^67 < (17:ℕ)^17 := by decide
    omega
  have hcd : x.c < x.d := by
    by_contra! he
    have := Nat.pow_le_pow_left he l
    omega
  have hpow : 3*16^l ≤ 2*17^l := by
    rw [show l = 17+(l-17) by omega, pow_add, pow_add, ← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
  have hc := Nat.mul_le_mul_right (x.c^l) hpow
  have hu := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left
    (show 17*x.c ≤ 16*x.d by omega) l)
  rw [mul_pow,mul_pow] at hu
  have ht := Nat.mul_lt_mul_of_pos_left (show 2*x.d^l < 3*x.c^l by omega)
    (show 0 < (16:ℕ)^l by positivity)
  linarith only [hc, hu, ht]

theorem four_sieve {a d l y : ℕ} (ha : 0 < a) (hd : 0 < d) (hc : a.Coprime d)
    (hl : 5 ≤ l) (hp : Nat.Prime l) (h42 : l ≤ 42)
    (hM : a+3*d < 3*(if l = 5 then 2^100 else 2^67))
    (hD : d < (if l = 5 then 2^100 else 2^67)) : block a d 3 ≠ y^l := by
  intro eq
  obtain ⟨c0,c1,c2,c3,x0,x1,x2,x3,h0,h1,h2,h3,h⟩ := four_power_coeffs ha hd hc hl eq
  obtain ⟨r,hr,s,hs,he⟩ := coeff_row h
  have hdata : Data a d l (row l r s) ⟨x0,x1,x2,x3⟩ := by
    rw [← he]
    intro i hi
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
    · simpa [Quad.get] using h0
    · simpa [Quad.get] using h1
    · exact h2
    · exact h3
  have hh := covered_prime hl hp h42
  rw [covered, List.all_eq_true] at hh
  have hh' := hh r (List.mem_range.mpr hr)
  rw [List.all_eq_true] at hh'
  have hsieve := hh' s (List.mem_range.mpr hs)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at hsieve
  rcases hsieve with ⟨hl',rfl,rfl⟩|hsieve
  · exact pure_high hl' ha hd hM hdata
  · exact FourSieve.sieve_contradiction ha hd (by omega) hc hdata hM hD hsieve

#print axioms four_sieve
end JSP546
