import JSP546.AllEven
import JSP546.CubeShort
import JSP546.OddHeight
import JSP546.OddCapacity

namespace JSP546
open Finset

theorem odd_limits {a d n y l : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d)
    (hn : 9≤n) (hu : n≤33) (hl : 3≤l) (hp : l.Prime) (eq : block a d n = y^l) :
    (l = 3 ∧ n ≤ 13) ∨ (l = 5 ∧ n ≤ 10) ∨ (l = 7 ∧ n = 9) := by
  have hm := OddSharp.height ha hd hc hl eq hn hu
  obtain ⟨h9,h10,h11,h14,h15⟩ := odd_capacity ha hd hc hn hu hl eq
  have hle : n ≤ 14 := by
    by_contra! h
    rw [show OddSharp.ceiling n = 15 by unfold OddSharp.ceiling; split_ifs <;> omega] at hm
    exact hm.not_ge (h15 h)
  have hl' : l = 3 ∨ l = 5 ∨ l = 7 ∨ 11 ≤ l := by
    by_cases hl' : 11 ≤ l
    · omega
    have hlt : l < 11 := by omega
    interval_cases l <;> first | omega | exact absurd hp (by decide)
  by_cases h : n=9
  · rw [h] at hm
    change a+9*d < 2^49 at hm
    have := h9 h
    subst n
    omega
  by_cases h' : n=10
  · rw [h'] at hm
    change a+10*d < 2^28 at hm
    have := h10 h'
    subst n
    omega
  have h24 : OddSharp.ceiling n ≤ 24 := by unfold OddSharp.ceiling; split_ifs <;> omega
  have h3 : l=3 := by
    by_contra! h'
    exact (hm.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) h24)).not_ge
      (h11 (by omega) hle (by omega))
  refine Or.inl ⟨h3,?_⟩
  by_contra! hn'
  have he : n=14 := by omega
  have := h14 he h3
  subst n
  exact hm.not_ge this

theorem third_checkpoint {a d k y l : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d)
    (hk : 4≤k) (hl : 2≤l) (eq : ∏ i ∈ range k, (a+i*d) = y^l) :
    CubeMap.Point ∨ (12≤k ∧ k≤14 ∧ ∃ z : ℕ, ∏ i ∈ range k, (a+i*d) = z^3) ∨
    (6≤k ∧ k≤11 ∧ ∃ p z : ℕ, p.Prime ∧ 5≤p ∧ p ∣ l ∧
      (k≤9 ∨ (k=10 ∧ p≤7) ∨ (k=11 ∧ p=5)) ∧ ∏ i ∈ range k, (a+i*d) = z^p) := by
  rcases short_remaining ha hd hc hk hl eq with ⟨rfl,h⟩|⟨h6,h34,p,z,hp,h3,hpl,hz⟩
  · rcases remaining_cases ha hd hc hk hl eq with ⟨_,h6,_⟩|⟨_,_,_,p,z,hp,h3,_,hz⟩
    · omega
    have hp3 : p=3 := by
      by_contra! hne
      have h5 : 5 ≤ p := by
        by_contra! h'
        exact (by decide : ¬ Nat.Prime 4) ((show p=4 by omega) ▸ hp)
      exact four_high_prime ha hd hc h5 hp hz
    subst p
    obtain ⟨X,D,Y,hX,_,hne,⟨M,hM⟩,ho,hY⟩ := genus_two_odd_of_cube ha hd hc (y:=z) hz
    rw [hM] at hY
    push_cast at hY
    exact Or.inl ⟨M,D,Y,by exact_mod_cast ho,by omega,by omega,hY⟩
  obtain _|n := k
  · omega
  have hm : (9≤n → (p=3 ∧ n≤13) ∨ (p=5 ∧ n≤10) ∨ (p=7 ∧ n=9)) :=
    fun hn => odd_limits ha hd hc hn (by omega) h3 hp hz
  by_cases h : p=3
  · subst p
    by_cases hn : n ≤ 10
    · exact Or.inl (CubeMap.short_point ha hd hc h6 (by omega) hz)
    exact Or.inr (Or.inl ⟨by omega,by omega,z,hz⟩)
  · have h5 : 5 ≤ p := by
      by_contra! h'
      exact (by decide : ¬ Nat.Prime 4) ((show p=4 by omega) ▸ hp)
    exact Or.inr (Or.inr ⟨h6,by omega,p,z,hp,h5,hpl,by omega,hz⟩)
#print axioms odd_limits
#print axioms third_checkpoint
end JSP546
