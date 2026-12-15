import JSP546.Five

namespace JSP546
namespace Five

def Directed (d x u v w t : ℕ) : Prop :=
  (x+d=u ∧ u+d=v ∧ v+d=w ∧ w+d=t) ∨ (t+d=w ∧ w+d=v ∧ v+d=u ∧ u+d=x)

lemma middle {v : ℕ} (h : ∃ g z : ℕ, g ∣ 4 ∧ v = g*z^2) :
    v%8 = 0 ∨ v%8 = 1 ∨ v%8 = 2 ∨ v%8 = 4 := by
  obtain ⟨g,z,hg,rfl⟩ := h
  have hle := Nat.le_of_dvd (by decide : 0 < 4) hg
  have hm := square_mod z
  interval_cases g <;> norm_num at hg <;> omega

set_option maxHeartbeats 600000 in
theorem endpoint {d x u v w t y : ℕ} (hx : 0 < x) (hu : 0 < u) (hw : 0 < w)
    (hc : x.Coprime d) (hcu : u.Coprime d) (hcw : w.Coprime d)
    (ha : Directed d x u v w t) (h3 : ¬3 ∣ x) (he : x*u*v*w*t = y^2) :
    ∃ z : ℕ, x = z^2 := by
  unfold Directed at ha
  apply last (kernel (u:=u) (v:=v) (w:=w) (t:=t) (i:=1) (j:=2) (k:=3) (l:=4) (y:=y)
    hx hc (by unfold Gap; omega) (by unfold Gap; omega)
    (by unfold Gap; omega) (by unfold Gap; omega) (by rw [← he]; ring)) h3
  by_cases h : 2 ∣ x
  · have hd : ¬2 ∣ d := by
      intro h'
      have := Nat.dvd_gcd h h'
      rw [hc.gcd_eq_one] at this
      omega
    have h1 := inner (x:=u) (kernel (u:=x) (v:=v) (w:=w) (t:=t) (i:=1) (j:=1)
      (k:=2) (l:=3) (y:=y) hu hcu (by unfold Gap; omega) (by unfold Gap; omega)
        (by unfold Gap; omega) (by unfold Gap; omega) (by rw [← he]; ring)) (by omega)
    have h2 := inner (x:=w) (kernel (u:=t) (v:=v) (w:=u) (t:=x) (i:=1) (j:=1)
      (k:=2) (l:=3) (y:=y) hw hcw (by unfold Gap; omega) (by unfold Gap; omega)
        (by unfold Gap; omega) (by unfold Gap; omega) (by rw [← he]; ring)) (by omega)
    have hw1 : w%8 = 1 := by
      have hnd : ¬3 ∣ w := by clear * - ha h3; omega
      exact h2.resolve_right (fun h => hnd h.2)
    have hu3 : u%8 = 3 := by
      have h4 : u%4 ≠ w%4 := by clear * - ha hd; omega
      clear * - hw1 h4 h1
      omega
    have hv := middle (v:=v) (kernel (u:=t) (v:=w) (w:=u) (t:=x) (i:=2) (j:=1)
      (k:=1) (l:=2) (y:=y) (by omega : 0 < v)
      (show v.Coprime d from by
        rcases ha with h'|h'
        · rw [← h'.2.1]; exact Nat.coprime_add_self_left.mpr hcu
        · rw [← h'.2.1]; exact Nat.coprime_add_self_left.mpr hcw)
      (by unfold Gap; omega) (by unfold Gap; omega)
      (by unfold Gap; omega) (by unfold Gap; omega) (by rw [← he]; ring))
    have hv2 : v%8 = 2 := by
      have hsum : u+w = 2*v := by omega
      clear * - hsum hw1 hu3 hv
      omega
    right
    have hsum : x+v = 2*u := by omega
    clear * - hsum hv2 hu3
    omega
  · exact Or.inl h

lemma remaining {x r z y : ℕ} (hx : 0 < x) (hz : x = z^2) (he : x*r = y^2) :
    ∃ b : ℕ, r = b^2 := by
  have h : z ∣ y := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (by rw [← he,← hz]; exact dvd_mul_right _ _)
  obtain ⟨b,rfl⟩ := h
  rw [mul_pow,← hz] at he
  exact ⟨b,Nat.mul_left_cancel hx he⟩

end Five

theorem five_square {a d y : ℕ} (ha : 0 < a) (hd : 0 < d) (hc : a.Coprime d) :
    ∏ i ∈ Finset.range 5, (a+i*d) ≠ y^2 := by
  intro he
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, zero_mul, add_zero] at he
  have cg (i : ℕ) : (a+i*d).Coprime d := (Nat.coprime_add_mul_right_left _ _ _).mpr hc
  have h1 : (a+d).Coprime d := Nat.coprime_add_self_left.mpr hc
  by_cases h : 3 ∣ a
  · have h4 : ¬3 ∣ a+4*d := by
      intro h'
      have hh := Nat.dvd_gcd h (show 3 ∣ d by omega)
      rw [hc.gcd_eq_one] at hh
      omega
    obtain ⟨z,hz⟩ := Five.endpoint (v:=a+2*d) (t:=a) (y:=y) (by omega) (by omega) (by omega)
      (cg 4) (cg 3) h1 (by unfold Five.Directed; omega) h4 (by rw [← he]; ring)
    obtain ⟨b,hb⟩ := Five.remaining (r:=a*(a+d)*(a+2*d)*(a+3*d)) (y:=y)
      (by omega) hz (by rw [← he]; ring)
    apply four_square a d b ha hd hc
    simpa only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, zero_mul, add_zero] using hb
  · obtain ⟨z,hz⟩ := Five.endpoint (v:=a+2*d) (t:=a+4*d) (y:=y) ha (by omega) (by omega)
      hc h1 (cg 3) (by unfold Five.Directed; omega) h he
    obtain ⟨b,hb⟩ := Five.remaining (r:=(a+d)*(a+2*d)*(a+3*d)*(a+4*d)) (y:=y)
      ha hz (by rw [← he]; ring)
    apply four_square (a+d) d b (by omega) hd h1
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, zero_mul, add_zero]
    rw [← hb]
    ring

theorem five_even {a d y l : ℕ} (ha : 0 < a) (hd : 0 < d) (hc : a.Coprime d)
    (hl : 2 ∣ l) : ∏ i ∈ Finset.range 5, (a+i*d) ≠ y^l := by
  obtain ⟨b,rfl⟩ := hl
  rw [Nat.mul_comm 2 b, pow_mul]
  exact five_square ha hd hc

#print axioms five_square
#print axioms five_even
end JSP546
