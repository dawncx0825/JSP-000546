import JSP546.Isolated
import JSP546.FullAway

namespace JSP546

lemma FullAway.weaken {r s c x : ℕ} (h : FullAway r c x) (hs : s ≤ r) :
    FullAway s c x := fun p hp hn hd => hs.trans (h p hp hn hd)

theorem odd_height {l t : ℕ} (ht : 1 < t) (ho : ¬2 ∣ t) (hf : FullAway l 1 t) :
    3^l ≤ t := by
  obtain ⟨p,hp,hpt⟩ := Nat.exists_prime_and_dvd (by omega : t ≠ 1)
  have hne : p ≠ 2 := by intro h; apply ho; rwa [← h]
  have := hp.two_le
  have hf' := hf p hp hp.not_dvd_one hpt
  exact (Nat.pow_le_pow_left (by omega : 3 ≤ p) l).trans (Nat.le_of_dvd (by omega)
    ((hp.pow_dvd_iff_le_factorization (by omega)).mpr hf'))

theorem four_local {a d y l : ℕ}
    (ha : 0 < a) (hd : 0 < d) (hc : a.Coprime d) (eq : block a d 3 = y^l) :
    ∃ T U V : ℕ, 0 < T ∧ 0 < U ∧ 0 < V ∧ U.Coprime V ∧ T+U = V ∧ U ≤ 3*T ∧
     FullAway l 1 T ∧ FullAway l 6 U ∧ FullAway l 6 V ∧ d < T ∧
     a+3*d ≤ 3*T ∧ 3^l ≤ T := by
  have h2 := (Nat.coprime_add_mul_right_left a d 2).mpr hc
  by_cases ho : 2 ∣ a+d
  · have hao : ¬2 ∣ a := by
      intro h
      have ht := Nat.dvd_gcd h (show 2 ∣ d by omega)
      rw [hc.gcd_eq_one] at ht
      omega
    have ht : ¬2 ∣ a+2*d := by omega
    have hf : FullAway l 1 (a+2*d) := four_inner_full ha hc eq (Or.inr rfl) ht
    have hco := (Nat.prime_two.coprime_iff_not_dvd.mpr hao).symm.mul_right
      (Nat.coprime_self_add_right.mpr hc)
    have hu := four_outer_full (i:=0) ha hc eq (by decide)
    have hv := four_twice_full (i:=1) ha hc eq (by decide)
    simp only [zero_mul,add_zero,one_mul] at hu hv
    exact ⟨a+2*d,a,2*(a+d),by omega,ha,by omega,hco,by omega,by omega,
      hf,hu,hv,by omega,by omega,odd_height (by omega) ht hf⟩
  · have huo : ¬2 ∣ a+3*d := by omega
    have hf : FullAway l 1 (a+d) := by
      simpa only [FullAway, one_mul] using four_inner_full (i:=1) ha hc eq
        (Or.inl rfl) (by simpa only [one_mul] using ho)
    have hcu : (a+3*d).Coprime (a+2*d) := by
      rw [show a+3*d = a+2*d+d by omega, Nat.coprime_self_add_left]
      exact h2.symm
    have hco := (Nat.prime_two.coprime_iff_not_dvd.mpr huo).symm.mul_right hcu
    exact ⟨a+d,a+3*d,2*(a+2*d),by omega,by omega,by omega,hco,by omega,by omega,
      hf,four_outer_full ha hc eq (by decide),four_twice_full ha hc eq (by decide),
      by omega,by omega,odd_height (by omega) ho hf⟩

#print axioms four_local
end JSP546
