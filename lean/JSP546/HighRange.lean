import JSP546.InnerHeight
import JSP546.OddHeight
namespace JSP546.High

theorem bounds {a d y k l : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d)
    (hk : 6≤k) (hu : k≤11) (hl : 5≤l) (hp : l.Prime)
    (hs : k≤9 ∨ (k=10 ∧ l≤7) ∨ (k=11 ∧ l=5)) (eq : block a d (k-1) = y^l) :
    l≤31 ∧ a+(k-1)*d < if l=5 then 2^129 else 2^86 := by
  by_cases hk' : k ≤ 9
  · obtain ⟨h35,hm,_⟩ := inner_height ha hd hc (by omega) (by omega) eq hl hp
    have h31 : l≤31 := by
      by_contra! hh
      have ht : ∀ p : Fin 36, p.val.Prime → p.val≤31 := by decide +kernel
      exact hh.not_ge (ht ⟨l,by omega⟩ hp)
    refine ⟨h31,?_⟩
    split_ifs at hm ⊢ <;> omega
  have hm := OddSharp.height ha hd hc (by omega) eq (by omega) (by omega)
  have hh : OddSharp.ceiling (k-1) ≤ 49 := by unfold OddSharp.ceiling; split_ifs <;> decide
  exact ⟨by omega,hm.trans_le ((Nat.pow_le_pow_right (by decide : 0<2) hh).trans
    (by split <;> decide))⟩
#print axioms bounds
end JSP546.High
