import JSP546.CenterForce
import JSP546.Force
import JSP546.Bertrand

namespace JSP546

theorem central_height {b h X M : ℕ} {D : ℤ} (hx : 0<X) (hm : X ≤ M) (hd : D.natAbs ≤ M)
    (hb : (0≤b ∧ b≤12 ∧ h=1) ∨ (b=1 ∧ h=2))
    (hE : (h:ℤ)*X-b*D ≠ 0)
    (hr : ∀ i : ℕ, i≤10 → ∃ r : ℤ, ((b:ℤ)+i*h)*(X+i*D)=r^2) :
    (100:ℝ) ≤ Real.log M := by
  by_cases h0 : b=0
  · have h1 : h=1 := by omega
    subst b h
    apply Force.height (D:=D) hx hm
    intro i _ hi
    simpa using hr i hi
  have ht := center_height (b:=b) (h:=h) (X:=X) (D:=D)
    (hb.imp_left (fun h => ⟨by omega,h.2⟩)) hE hr
  have bound : ((h:ℤ)*X-b*D).natAbs ≤ 16*M := by
    refine (Int.natAbs_sub_le _ _).trans ?_
    simp only [Int.natAbs_mul, Int.natAbs_natCast]
    have hh := Nat.mul_le_mul (show h≤2 by omega) hm
    have hb' := Nat.mul_le_mul (show b≤12 by omega) hd
    omega
  have hl := Real.log_le_log
    (Nat.cast_pos.mpr (Int.natAbs_pos.mpr hE) : (0:ℝ)<((h:ℤ)*X-b*D).natAbs)
    (show (↑((h:ℤ)*X-b*D).natAbs:ℝ) ≤ (2:ℝ)^4*M by
      exact_mod_cast (show ((h:ℤ)*X-b*D).natAbs ≤ 2^4*M from bound))
  rw [Real.log_mul (by norm_num) (by exact_mod_cast (show M≠0 by omega)), Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  linarith [Real.log_two_lt_d9]

theorem center_forward {a d y n b h L : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d)
    (hn : 20 ≤ n) (eq : block a d n = y^2)
    (hl : 4 ≤ L) (hu : L+10≤n)
    (hb : (0≤b ∧ b≤12 ∧ h=1) ∨ (b=1 ∧ h=2))
    (hr : ∀ i : ℕ, i≤10 → ∃ r : ℕ, (b+i*h)*(a+(L+i)*d)=r^2) :
    (100:ℝ) ≤ Real.log (a+n*d : ℕ) := by
  have hL := Nat.mul_le_mul_right d (show L≤n by omega)
  have hdM := Nat.mul_le_mul_right d (show 1≤n by omega)
  have hE : (h:ℤ)*(a+L*d:ℕ)-b*(d:ℤ) ≠ 0 := by
    intro e
    have en : h*(a+L*d)=b*d := by exact_mod_cast sub_eq_zero.mp e
    have hbd := Nat.mul_le_mul_right d (show b≤12 by omega)
    rcases hb with ⟨_,_,rfl⟩|⟨rfl,rfl⟩
    · rw [one_mul] at en
      have hda := (Nat.dvd_add_iff_left (dvd_mul_left d L)).mpr
        (show d ∣ a+L*d from ⟨b,by rw [en,mul_comm]⟩)
      have hd1 := Nat.dvd_one.mp (hc.gcd_eq_one ▸ Nat.dvd_gcd hda (dvd_refl d))
      subst d
      simp only [mul_one] at en
      exact consecutive_small ha (by omega) (by omega) (by decide : 2≤2) eq
    · have := Nat.mul_le_mul_right d hl
      omega
  apply central_height (X:=a+L*d) (D:=d) (by omega) (by omega) (by simpa using
    (show d ≤ a+n*d by omega)) hb hE
  intro i hi
  obtain ⟨r,h⟩ := hr i hi
  refine ⟨r,?_⟩
  rw [Nat.add_mul L i d, ← Nat.add_assoc] at h
  exact_mod_cast h

theorem center_reverse {a d n b h L : ℕ} (ha : 0<a) (hd : 0<d)
    (hu : L+10≤n)
    (hb : (0≤b ∧ b≤12 ∧ h=1) ∨ (b=1 ∧ h=2))
    (hr : ∀ i : ℕ, i≤10 → ∃ r : ℕ, (b+i*h)*(a+(L+(10-i))*d)=r^2) :
    (100:ℝ) ≤ Real.log (a+n*d : ℕ) := by
  have hL := Nat.mul_le_mul_right d hu
  have hdM := Nat.mul_le_mul_right d (show 1≤n by omega)
  have hE : (h:ℤ)*(a+(L+10)*d:ℕ)-b*(-(d:ℤ)) ≠ 0 := by
    have : 0<h := by omega
    rw [mul_neg,sub_neg_eq_add]
    positivity
  apply central_height (X:=a+(L+10)*d) (D:=-(d:ℤ)) (by omega) (by omega)
    (by simpa using (show d ≤ a+n*d by omega)) hb hE
  intro i hi
  obtain ⟨r,hr⟩ := hr i hi
  have hh : ((b:ℤ)+i*h)*(a+(L+(↑(10-i:ℕ):ℤ))*d)=(r:ℤ)^2 := by exact_mod_cast hr
  rw [Nat.cast_sub hi] at hh
  refine ⟨r,?_⟩
  rw [← hh]
  push_cast
  ring

#print axioms center_forward
#print axioms center_reverse
end JSP546
