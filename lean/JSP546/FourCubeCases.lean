import JSP546.FourCoeffs
import JSP546.FourCubic

open Nat Finset
namespace JSP546

private def allowed (c r : ℕ) : Prop := r%7=0 ∨ r%7=c%7 ∨ r%7=c*6%7

private instance (c r : ℕ) : Decidable (allowed c r) := by unfold allowed; infer_instance

private lemma cube_class {a d c x : ℕ} (i : ℕ) (he : a+i*d = c*x^3) :
    allowed c (a%7 + i*(d%7)) := by
  have hu : (a%7 + i*(d%7))%7 = c*x^3%7 := by
    rw [Nat.mod_add_mod, Nat.add_mod, Nat.mul_mod_mod, ← Nat.add_mod, he]
  have hh : x^3%7=0 ∨ x^3%7=1 ∨ x^3%7=6 := by
    rw [Nat.pow_mod]
    have h : ∀ i : Fin 7, i.val^3%7=0 ∨ i.val^3%7=1 ∨ i.val^3%7=6 := by decide
    exact h ⟨_, Nat.mod_lt _ (by decide)⟩
  unfold allowed
  rw [hu, ← Nat.mul_mod_mod]
  rcases hh with h|h|h <;> simp [h]

private def test (c0 c1 c2 c3 : ℕ) : Prop :=
  ∀ a d : Fin 7, a.val = 0 ∧ d.val = 0 ∨
    ¬ (allowed c0 (a.val+0*d.val) ∧ allowed c1 (a.val+1*d.val) ∧
       allowed c2 (a.val+2*d.val) ∧ allowed c3 (a.val+3*d.val))

private instance (c0 c1 c2 c3 : ℕ) : Decidable (test c0 c1 c2 c3) := by
  unfold test; infer_instance

private theorem exclude7 {a d x0 x1 x2 x3 c0 c1 c2 c3 : ℕ}
    (hc : a.Coprime d) (h0 : a = c0*x0^3) (h1 : a+d = c1*x1^3)
    (h2 : a+2*d = c2*x2^3) (h3 : a+3*d = c3*x3^3) (ht : test c0 c1 c2 c3) : False := by
  have h := ht ⟨a%7,Nat.mod_lt _ (by decide)⟩ ⟨d%7,Nat.mod_lt _ (by decide)⟩
  rcases h with ⟨hu,hv⟩ | h
  · have hdv := Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr hu) (Nat.dvd_iff_mod_eq_zero.mpr hv)
    rw [hc.gcd_eq_one] at hdv
    exact (by decide : ¬7∣1) hdv
  · exact h ⟨cube_class (a:=a) (d:=d) 0 (by simpa using h0),
      cube_class (a:=a) (d:=d) 1 (by simpa using h1),cube_class 2 h2,cube_class 3 h3⟩

private theorem exclude2 {a d y x w : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hc : a.Coprime d) (eq : block a d 3 = y^3)
    (he : 2 ∣ a ∨ 2 ∣ a+3*d)
    (hx : a = 2*x^3 ∨ a = x^3) (hw : a+3*d = 2*w^3 ∨ a+3*d = w^3) : False := by
  have ho : Odd d := by
    rw [Nat.odd_iff]
    by_contra h
    have g := Nat.dvd_gcd (by omega : 2∣a) (by omega : 2∣d)
    rw [hc.gcd_eq_one] at g
    omega
  have h3 : ¬3∣a := by
    intro h
    have ht : 3∣a+3*d := by omega
    have hx3 : 3 ∣ x := by
      apply Nat.prime_three.dvd_of_dvd_pow (n:=3)
      rcases hx with hx|hx <;> omega
    have hw3 : 3 ∣ w := by
      apply Nat.prime_three.dvd_of_dvd_pow (n:=3)
      rcases hw with hw|hw <;> omega
    have dx : 27 ∣ x^3 := pow_dvd_pow_of_dvd hx3 3
    have dw : 27 ∣ w^3 := pow_dvd_pow_of_dvd hw3 3
    have hdv : 3 ∣ d := by rcases hx with hx|hx <;> rcases hw with hw|hw <;> omega
    have he := Nat.dvd_gcd h hdv
    rw [hc.gcd_eq_one] at he
    omega
  exact four_cubic_odd a d y 3 ha hd hc (by decide) h3 ho eq

def cube_row (a d u v w z : ℕ) : Prop :=
  ∃ x0 x1 x2 x3 : ℕ, a = u*x0^3 ∧ a+d = v*x1^3 ∧ a+2*d = w*x2^3 ∧ a+3*d = z*x3^3

set_option maxHeartbeats 1500000 in
theorem four_cube_cases {a d y : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hc : a.Coprime d) (eq : block a d 3 = y^3) :
    cube_row a d 1 1 1 1 ∨ cube_row a d 6 1 4 9 ∨ cube_row a d 9 4 1 6 ∨
    cube_row a d 36 1 2 3 ∨ cube_row a d 3 2 1 36 := by
  obtain ⟨c0,c1,c2,c3,x0,x1,x2,x3,h0,h1,h2,h3,b0,b1,b2,b3,t0,t3,
    hc0,hc1,hc2,hc3,hb,ht⟩ := four_power_coeffs₂ ha hd hc (by decide) eq
  rw [hc0] at h0
  rw [hc1] at h1
  rw [hc2] at h2
  rw [hc3] at h3
  clear hc0 hc1 hc2 hc3 c0 c1 c2 c3
  rcases hb with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|
       ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
    rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨x0,x1,x2,x3,h0,h1,h2,h3⟩
  · exact (exclude7 hc h0 h1 h2 h3 (by decide)).elim
  · exact (exclude7 hc h0 h1 h2 h3 (by decide)).elim
  · exact (exclude2 ha hd hc eq (x:=x0) (w:=x3)
      (Or.inl (by rw [h0]; exact dvd_mul_of_dvd_left (by decide) _))
      (Or.inl h0) (Or.inr (by simpa using h3))).elim
  · exact Or.inr (Or.inl ⟨x0,x1,x2,x3,h0,h1,h2,h3⟩)
  · exact (exclude7 hc h0 h1 h2 h3 (by decide)).elim
  · exact (exclude7 hc h0 h1 h2 h3 (by decide)).elim
  · exact (exclude7 hc h0 h1 h2 h3 (by decide)).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x0,x1,x2,x3,h0,h1,h2,h3⟩)))
  · exact (exclude7 hc h0 h1 h2 h3 (by decide)).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨x0,x1,x2,x3,h0,h1,h2,h3⟩)))
  · exact (exclude7 hc h0 h1 h2 h3 (by decide)).elim
  · exact (exclude2 ha hd hc eq (x:=x0) (w:=x3)
      (Or.inr (by rw [h3]; exact dvd_mul_of_dvd_left (by decide) _))
      (Or.inr (by simpa using h0)) (Or.inl h3)).elim
  · exact (exclude7 hc h0 h1 h2 h3 (by decide)).elim
  · exact Or.inr (Or.inr (Or.inl ⟨x0,x1,x2,x3,h0,h1,h2,h3⟩))

#print axioms four_cube_cases
end JSP546
