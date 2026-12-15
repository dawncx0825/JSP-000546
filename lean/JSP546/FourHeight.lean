import JSP546.FourLocal
import JSP546.CyclicHeight

/-! Explicit finite ranges for the four-term modular sieve. -/
namespace JSP546

theorem four_height {a d y l : ℕ}
    (ha : 0 < a) (hd : 0 < d) (hc : a.Coprime d)
    (hl : 5 ≤ l) (hp : l.Prime) (eq : block a d 3 = y^l) :
    l ≤ 42 ∧ a+3*d < 3*(if l=5 then 2^100 else 2^67) ∧
      d < (if l=5 then 2^100 else 2^67) := by
  obtain ⟨T,U,V,ht,hu,hv,cop,sum,hle,ft,fu,fv,hdT,hM,hbase⟩ :=
    four_local ha hd hc eq
  have bound : T < (if l=5 then 2^100 else 2^67) := by
    split
    · exact CyclicBound.five_bound ht hu hv cop sum hle
        (ft.weaken hl) (fu.weaken (by omega)) (fv.weaken (by omega))
    · rename_i hne
      have h6 : l ≠ 6 := by
        intro e
        rw [e] at hp
        exact (by decide : ¬ Nat.Prime 6) hp
      exact CyclicBound.seven_bound ht hu hv cop sum hle
        (ft.weaken (by omega)) (fu.weaken (by omega)) (fv.weaken (by omega))
  refine ⟨?_, hM.trans_lt (Nat.mul_lt_mul_of_pos_left bound (by decide)), hdT.trans bound⟩
  by_contra! h
  rw [ite_eq_right (show l ≠ 5 by omega)] at bound
  have lower := Nat.pow_le_pow_right (by decide : 0 < 3) (show 43 ≤ l by omega)
  exact (not_lt.mpr (by decide : (2:ℕ)^67 ≤ 3^43)) (lower.trans_lt (hbase.trans_lt bound))

#print axioms four_height
end JSP546
