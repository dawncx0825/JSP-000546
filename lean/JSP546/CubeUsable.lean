import JSP546.CubeMap
namespace JSP546.CubeMap
open JSP546.Tight
private theorem primitive {a d : ℕ} (hc : a.Coprime d) (m : ℕ) :
    reject m (a%m) (d%m) = false := by
  let g := Nat.gcd (Nat.gcd (a%m) (d%m)) m
  have hv : g ∣ m := Nat.gcd_dvd_right _ _
  have hh : g ∣ Nat.gcd (a%m) (d%m) := Nat.gcd_dvd_left _ _
  have h₁ : g ∣ a := (Nat.dvd_mod_iff hv).mp (dvd_trans hh (Nat.gcd_dvd_left _ _))
  have h₂ : g ∣ d := (Nat.dvd_mod_iff hv).mp (dvd_trans hh (Nat.gcd_dvd_right _ _))
  have he := Nat.dvd_gcd h₁ h₂
  rw [hc.gcd_eq_one,Nat.dvd_one] at he
  simp [reject, show Nat.gcd (Nat.gcd (a%m) (d%m)) m = 1 from he]

def Live (m a d b : ℕ) : Prop := b.testBit (a%m*m+d%m) = true

private theorem full_live {m : ℕ} (hm : 0 < m) (a d : ℕ) : Live m a d (full m) := by
  rw [Live,full,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  have ha := Nat.mod_lt a hm
  have hd := Nat.mod_lt d hm
  have h := Nat.mul_le_mul_right m (show a%m+1 ≤ m by omega)
  rw [Nat.add_mul,one_mul] at h
  omega

private theorem live_ne {m a d b : ℕ} (h : Live m a d b) : b ≠ 0 := by
  rintro rfl
  simp [Live] at h

private theorem shift_aux {a y m : ℕ} (ha : a < m) (hy : y < m) :
    ((a+y)%m+m-y)%m = a := by
  by_cases hh : a+y < m
  · rw [Nat.mod_eq_of_lt hh, show a+y+m-y=a+m by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt ha]
  · rw [Nat.mod_eq_sub_mod (by omega : a+y ≥ m),
      Nat.mod_eq_of_lt (by omega : a+y-m<m),show a+y-m+m-y=a by omega, Nat.mod_eq_of_lt ha]

private theorem step_live {a d i c x m t : ℕ} (hc : a.Coprime d) (hm : 0 < m)
    (ht : rowCheck m = true) (hi : i < 11) (he : a+i*d=c*x^3)
    (hb : Live m a d t) : Live m a d (t &&& mask m i c) := by
  have hz : shift m i (c%m) (d%m) (x%m) = a%m := by
    unfold shift
    rw [Nat.mod_mul_mod,← Nat.mul_mod_mod c ((x%m)^3) m,← Nat.pow_mod, Nat.mul_mod_mod,← he]
    have h : (a+i*d)%m = (a%m+i*(d%m)%m)%m := by rw [Nat.mul_mod_mod,← Nat.add_mod]
    rw [h]
    exact shift_aux (Nat.mod_lt _ hm) (Nat.mod_lt _ hm)
  rw [rowCheck,List.all_eq_true] at ht
  have h₁ := ht i (List.mem_range.mpr hi)
  rw [List.all_eq_true] at h₁
  have h₂ := h₁ (c%m) (List.mem_range.mpr (Nat.mod_lt _ hm))
  rw [List.all_eq_true] at h₂
  have h₃ := h₂ (d%m) (List.mem_range.mpr (Nat.mod_lt _ hm))
  rw [List.all_eq_true] at h₃
  have h₄ := h₃ (x%m) (List.mem_range.mpr (Nat.mod_lt _ hm))
  rw [Live, Nat.testBit_and, Bool.and_eq_true]
  exact ⟨hb,by simpa only [hz,primitive hc,Bool.false_or,mask,Nat.mod_mod] using h₄⟩


theorem usable {a d k m : ℕ} {c x : ℕ → ℕ}
    (hc : a.Coprime d) (hm : 0 < m) (ht : rowCheck m = true) (hk : k ≤ 11)
    (he : ∀ i < k, a+i*d=c i*(x i)^3) : bits m c k ≠ 0 := by
  apply live_ne (a:=a) (d:=d) (m:=m)
  induction k with
  | zero => exact full_live hm a d
  | succ k ih =>
    exact step_live hc hm ht (by omega) (he k (by omega))
      (ih (by omega) (fun i hi => he i (by omega)))
end JSP546.CubeMap
