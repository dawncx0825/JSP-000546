import JSP546.InnerIndex
import JSP546.Cyclic30

/-! A common height bound for primitive blocks of six to nine terms. -/
namespace JSP546
namespace Inner

theorem adjacent {a d : ℕ} (hc : a.Coprime d) (i : ℕ) :
    (a+i*d).Coprime (a+(i+1)*d) := by
  rw [Nat.succ_mul,← add_assoc,Nat.coprime_self_add_right]
  exact (Nat.coprime_add_mul_right_left a d i).mpr hc

theorem indices {i n : ℕ} (h1 : 1≤ i) (hi : i<n) (hn : 5≤n) (hn' : n≤8) :
    ∃ j k : ℕ, 2≤j ∧ j≤6 ∧ j≤n ∧ 2≤k ∧ k≤6 ∧ k≤n ∧
      (j=k+1 ∨ k=j+1) ∧ i+j=2*k ∧ j≤3*i := by
  by_cases h : i≤3
  · exact ⟨i+2,i+1,by omega⟩
  · exact ⟨i-2,i-1,by omega⟩

theorem full30 {a d n y l i : ℕ} (ha : 0<a) (hc : a.Coprime d) (hn : n≤8)
    (eq : block a d n = y^l) (h1 : 2≤ i) (hi : i≤6) (hin : i≤n) :
    FullAway l 30 (a+i*d) := by
  intro p hp he hdv
  have h7 : 7≤p := by
    by_contra! h
    have hh : ∀ i : Fin 7, Nat.Prime i.val → i.val∣30 := by decide
    exact he (hh ⟨p,h⟩ hp)
  exact isolated_factor ha hc eq hin hp (by omega) (by omega) hdv

theorem twice30 {t l : ℕ} (ht : 0<t) (h : FullAway l 30 t) :
    FullAway l 30 (2*t) := by
  intro p hp he hdv
  rw [Nat.factorization_mul (by decide : 2≠0) ht.ne',Finsupp.add_apply]
  refine le_trans (h p hp he ?_) (Nat.le_add_left _ _)
  exact (hp.dvd_mul.mp hdv).resolve_left fun h => he (dvd_trans h (by decide : 2∣30))

theorem base5 {t l : ℕ} (ht : 1<t) (h2 : ¬2∣t) (h3 : ¬3∣t)
    (hf : FullAway l 1 t) : 5^l ≤ t := by
  obtain ⟨p,hp,hpt⟩ := Nat.exists_prime_and_dvd (by omega : t≠1)
  have h5 : 5≤p := by
    by_contra! h
    have hh : ∀ i : Fin 5, Nat.Prime i.val → i.val=2 ∨ i.val=3 := by decide
    have hs : p=2 ∨ p=3 := hh ⟨p,h⟩ hp
    rcases hs with rfl|rfl <;> contradiction
  exact (Nat.pow_le_pow_left h5 l).trans (Nat.le_of_dvd (by omega)
    ((hp.pow_dvd_iff_le_factorization (by omega)).mpr (hf p hp hp.not_dvd_one hpt)))

end Inner
open Inner

theorem inner_height {a d n y l : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d)
    (hn : 5≤n) (hn' : n≤8) (eq : block a d n=y^l) (hl : 5≤l) (hp : l.Prime) :
    l ≤ 35 ∧ a+n*d < 8*(if l=5 then 2^126 else 2^83) ∧
      d < (if l=5 then 2^126 else 2^83) := by
  obtain ⟨i,h1,hi,h2,h3,h5,h7⟩ := inner_index hc hn hn'
  obtain ⟨j,k,hj1,hj,hjn,hk1,hk,hkn,hadj,he,hj3⟩ := indices h1 hi hn hn'
  have ft := inner_full ha hc hn' eq hi h2 h3 h5 h7
  have fu := full30 ha hc hn' eq hj1 hj hjn
  have fv := twice30 (by omega : 0<a+k*d) (full30 ha hc hn' eq hk1 hk hkn)
  have ht : 1<a+i*d := by have := Nat.mul_le_mul_right d h1;omega
  have hu : 0<a+j*d := by omega
  have hv : 0<2*(a+k*d) := by omega
  have hs : (a+i*d)+(a+j*d) = 2*(a+k*d) := by
    have h := congrArg (fun x : ℕ => x*d) he
    change (i+j)*d = 2*k*d at h
    rw [Nat.add_mul,Nat.mul_assoc] at h
    omega
  have hle : a+j*d ≤ 3*(a+i*d) := by
    have h := Nat.mul_le_mul_right d hj3
    rw [Nat.mul_assoc] at h
    omega
  have had : (a+j*d).Coprime (a+k*d) := by
    rcases hadj with rfl|rfl
    · exact (adjacent hc k).symm
    · exact adjacent hc j
  have hcop := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (show ¬2∣a+j*d by omega)).symm.mul_right had
  have bound : a+i*d < (if l=5 then 2^126 else 2^83) := by
    split
    · exact CyclicBound.five_bound30 (by omega) hu hv hcop hs hle
        (ft.weaken hl) (fu.weaken (by omega)) (fv.weaken (by omega))
    · have h6 : l≠6 := by
        intro e
        rw [e] at hp
        exact (by decide : ¬ Nat.Prime 6) hp
      exact CyclicBound.seven_bound30 (by omega) hu hv hcop hs hle
        (ft.weaken (by omega)) (fu.weaken (by omega)) (fv.weaken (by omega))
  have := Nat.mul_le_mul_right d h1
  have := Nat.mul_le_mul_right d hn'
  refine ⟨?_,by omega,by omega⟩
  by_contra! h
  rw [ite_eq_right (show l≠5 by omega)] at bound
  have lower := Nat.pow_le_pow_right (by decide : 0<5) (show 36≤l by omega)
  exact (not_lt.mpr (by decide : (2:ℕ)^83 ≤ 5^36))
    (lower.trans_lt ((base5 ht h2 h3 ft).trans_lt bound))

#print axioms inner_height
end JSP546
