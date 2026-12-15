import JSP546.FourHeight

namespace JSP546

private theorem five_full {a d y l i : ℕ} (ha : 0<a) (hc : a.Coprime d)
    (eq : block a d 4 = y^l) (hi : i ≤ 4) :
    FullAway l 6 (a+i*d) := by
  intro p hp hn hv
  have h5 : 5 ≤ p := by
    by_contra! h
    have test : ∀ i : Fin 5, i.val.Prime → i.val ∣ 6 := by decide
    exact hn (test ⟨p,h⟩ hp)
  exact isolated_factor ha hc eq hi hp (by omega) (by omega) hv

private theorem five_special {a d y l i : ℕ} (ha : 0<a) (hc : a.Coprime d)
    (eq : block a d 4 = y^l) (hi : 1 ≤ i) (hi' : i ≤ 3)
    (ho : ¬ 2 ∣ a+i*d) (h3 : i=2 ∨ ¬3 ∣ a+i*d) :
    FullAway l 1 (a+i*d) := by
  intro p hp _ hv
  have hne : p ≠ 2 := by intro e; apply ho; rwa [← e]
  have := hp.two_le
  have ht : i=2 ∨ p≠3 := h3.imp_right (by intro h e; apply h; rwa [← e])
  exact isolated_factor ha hc eq (by omega) hp (by omega) (by omega) hv

private theorem five_height_aux {a d y l i j k : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d)
    (eq : block a d 4 = y^l) (hl : 5 ≤ l) (hp : Nat.Prime l)
    (hi : 1 ≤ i) (hi' : i ≤ 3) (hj : j ≤ 4) (hk : k ≤ 4)
    (ht : (a+i*d)+(a+j*d)=2*(a+k*d)) (hu : a+j*d ≤ 3*(a+i*d))
    (hcop : (a+j*d).Coprime (a+k*d))
    (ho : ¬2 ∣ a+i*d) (h3 : i=2 ∨ ¬3 ∣ a+i*d) :
    l ≤ 42 ∧ a+4*d < 4*(if l=5 then 2^100 else 2^67) ∧
      d < (if l=5 then 2^100 else 2^67) := by
  have ht0 : 1 < a+i*d := by have := Nat.mul_le_mul_right d hi; omega
  have ft := five_special ha hc eq hi hi' ho h3
  have fu := five_full ha hc eq hj
  have fv : FullAway l 6 (2*(a+k*d)) := by
    intro p h hn hv
    rw [Nat.factorization_mul (by decide : 2 ≠ 0) (show a+k*d ≠ 0 by omega), Finsupp.add_apply]
    refine le_trans (five_full ha hc eq hk p h hn ?_) (Nat.le_add_left _ _)
    exact (h.dvd_mul.mp hv).resolve_left fun h => hn (dvd_trans h (by decide : 2 ∣ 6))
  have cop := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (show ¬2 ∣ a+j*d by omega)).symm.mul_right hcop
  have hU : 0 < a+j*d := by omega
  have hV : 0 < 2*(a+k*d) := by omega
  have bound : a+i*d < (if l=5 then 2^100 else 2^67) := by
    split
    · exact CyclicBound.five_bound (by omega) hU hV cop ht hu
        (ft.weaken hl) (fu.weaken (by omega)) (fv.weaken (by omega))
    · rename_i hne
      have h6 : l ≠ 6 := by
        intro e
        rw [e] at hp
        exact (by decide : ¬ Nat.Prime 6) hp
      exact CyclicBound.seven_bound (by omega) hU hV cop ht hu
        (ft.weaken (by omega)) (fu.weaken (by omega)) (fv.weaken (by omega))
  have := Nat.mul_le_mul_right d hi
  refine ⟨?_,by omega,by omega⟩
  by_contra! h
  rw [ite_eq_right (show l ≠ 5 by omega)] at bound
  have lower := Nat.pow_le_pow_right (by decide : 0 < 3) (show 43 ≤ l by omega)
  exact (not_lt.mpr (by decide : (2:ℕ)^67 ≤ 3^43))
    (lower.trans_lt ((odd_height ht0 ho ft).trans_lt bound))

theorem five_height {a d y l : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d)
    (eq : block a d 4 = y^l) (hl : 5 ≤ l) (hp : Nat.Prime l) :
    l ≤ 42 ∧ a+4*d < 4*(if l=5 then 2^100 else 2^67) ∧
      d < (if l=5 then 2^100 else 2^67) := by
  have cop (i : ℕ) : (a+i*d).Coprime (a+(i+1)*d) := by
    rw [Nat.succ_mul,← add_assoc,Nat.coprime_self_add_right]
    exact (Nat.coprime_add_mul_right_left a d i).mpr hc
  by_cases h : 2 ∣ a+2*d
  · have hdo : ¬2 ∣ d := by
      intro h'
      have := Nat.dvd_gcd (by omega : 2 ∣ a) h'
      rw [hc.gcd_eq_one] at this
      omega
    by_cases h3 : 3 ∣ a+1*d
    · have hne : ¬3 ∣ a+3*d := by
        intro h'
        have := common_dvd_gap hc h' h3
        omega
      exact five_height_aux (i:=3) (j:=1) (k:=2) ha hd hc eq hl hp
        (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
        (cop 1) (by omega) (Or.inr hne)
    · exact five_height_aux (i:=1) (j:=3) (k:=2) ha hd hc eq hl hp
        (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
        (cop 2).symm (by omega) (Or.inr h3)
  · exact five_height_aux (i:=2) (j:=4) (k:=3) ha hd hc eq hl hp
      (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
      (cop 3).symm h (Or.inl rfl)

#print axioms five_height
end JSP546
