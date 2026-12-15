import JSP546.FourHeight
import JSP546.FourSieve

namespace JSP546
theorem four_high_prime {a d y l : ℕ} (ha : 0 < a) (hd : 0 < d) (hc : a.Coprime d)
    (hl : 5 ≤ l) (hp : l.Prime) : block a d 3 ≠ y^l := by
  intro eq
  obtain ⟨h42,hM,hD⟩ := four_height ha hd hc hl hp eq
  exact four_sieve ha hd hc hl hp h42 hM hD eq

theorem four_high {a d y l : ℕ} (ha : 0 < a) (hd : 0 < d) (hc : a.Coprime d)
    (hl : 2 ≤ l) (h2 : ¬ 2 ∣ l) (h3 : ¬ 3 ∣ l) :
    ∏ i ∈ Finset.range 4, (a+i*d) ≠ y^l := by
  obtain ⟨p,hp,hdv⟩ := Nat.exists_prime_and_dvd (by omega : l ≠ 1)
  have h5 : 5 ≤ p := by
    have := hp.two_le
    have hn : p ≠ 4 := by intro e; rw [e] at hp; exact (by decide : ¬ (4:ℕ).Prime) hp
    have hne : p ≠ 2 := by intro e; apply h2; rwa [← e]
    have hne' : p ≠ 3 := by intro e; apply h3; rwa [← e]
    omega
  obtain ⟨m,rfl⟩ := hdv
  rw [Nat.mul_comm p m, pow_mul]
  exact four_high_prime ha hd hc h5 hp

#print axioms four_high_prime
#print axioms four_high
end JSP546
