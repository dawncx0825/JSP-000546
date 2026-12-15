import JSP546.Five
import Mathlib.Tactic.IntervalCases

namespace JSP546.Six

theorem split {x y m n : ℕ} (hc : x.Coprime y) (hn : 0 < n) (he : x*y = n*m^2) :
    ∃ g h u v : ℕ, g*h = n ∧ x = g*u^2 ∧ y = h*v^2 := by
  obtain ⟨g,h,hg,hh,hen⟩ := exists_dvd_and_dvd_of_dvd_mul
    (show n ∣ x*y by rw [he]; exact dvd_mul_right _ _)
  obtain ⟨r,hr⟩ := hg
  obtain ⟨s,hs⟩ := hh
  have cr : r.Coprime s := (hc.of_dvd_left (show r ∣ x by rw [hr]; exact dvd_mul_left _ _)).of_dvd_right
    (show s ∣ y by rw [hs]; exact dvd_mul_left _ _)
  have hr' : IsUnit (gcd r s) := by rw [gcd_eq_nat_gcd, cr.gcd_eq_one]; exact isUnit_one
  rw [hr,hs,mul_mul_mul_comm g r h s,← hen] at he
  have ee := Nat.mul_left_cancel hn he
  obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow hr' ee
  obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow (by rwa [gcd_comm] : IsUnit (gcd s r))
    (show s*r=m^2 by rwa [mul_comm])
  exact ⟨g,h,u,v,hen.symm,by rw [hr,hu],by rw [hs,hv]⟩

def residues (g r : ℕ) : Prop := r = 0 ∨ r = g%8 ∨ r = (4*g)%8
instance (g r : ℕ) : Decidable (residues g r) := by unfold residues; infer_instance

lemma residue {x g z : ℕ} (hx : x = g*z^2) : residues g (x%8) := by
  rw [hx,Nat.mul_mod]
  rcases Five.square_mod z with h|h|h <;> rw [h] <;> simp [residues,Nat.mul_comm]

def row (g h i j : ℕ) : Prop :=
  ∀ a b c : Fin 8, residues 1 a.val → residues 1 b.val → residues g c.val →
    (a.val+b.val)%2 = 1 → residues h ((a.val+b.val+c.val)%8) →
    residues i ((a.val+c.val)%8) → residues j ((b.val+c.val)%8) →
    h=1 ∧ (i=1 ∨ j=1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma rows (g h i j : ℕ) (h5 : g*h=5) (h6 : i*j=6) : row g h i j := by
  have hg := Nat.le_of_dvd (by decide : 0<5) (show g ∣ 5 from ⟨h,h5.symm⟩)
  have hi := Nat.le_of_dvd (by decide : 0<6) (show i ∣ 6 from ⟨j,h6.symm⟩)
  have a : (g=1 ∧ h=5) ∨ (g=5 ∧ h=1) := by
    interval_cases g <;> omega
  have b : (i=1 ∧ j=6) ∨ (i=2 ∧ j=3) ∨ (i=3 ∧ j=2) ∨ (i=6 ∧ j=1) := by
    interval_cases i <;> omega
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    unfold row <;> decide +kernel

lemma choose_side {a b c m : ℕ} (hab : a*b=m^2) (hcd : c*(a+b+c)=5*m^2)
    (hef : (a+c)*(b+c)=6*m^2) (h1 : a.Coprime b) (h2 : c.Coprime (a+b+c))
    (h3 : (a+c).Coprime (b+c)) (ho : Odd (a+b)) :
    ∃ A B D E : ℕ, a=A^2 ∧ b=B^2 ∧ a+b+c=D^2 ∧ (a+c=E^2 ∨ b+c=E^2) := by
  obtain ⟨na,nb,A,B,hp,ha,hb⟩ := split h1 (by decide : 0<1) (by rw [hab,one_mul] : a*b=1*m^2)
  have ea : na = 1 := Nat.dvd_one.mp ⟨nb,hp.symm⟩
  have eb : nb = 1 := Nat.dvd_one.mp ⟨na,by rw [mul_comm,hp]⟩
  subst na nb
  rw [one_mul] at ha hb
  obtain ⟨g,h,C,D,h5,hc,hd⟩ := split h2 (by decide : 0<5) hcd
  obtain ⟨i,j,E,F,h6,he,hf⟩ := split h3 (by decide : 0<6) hef
  have hh := rows g h i j h5 h6 ⟨a%8,Nat.mod_lt _ (by decide)⟩
    ⟨b%8,Nat.mod_lt _ (by decide)⟩ ⟨c%8,Nat.mod_lt _ (by decide)⟩
    (residue (show a=1*A^2 by rw [one_mul,ha])) (residue (show b=1*B^2 by rw [one_mul,hb]))
    (residue hc) (by dsimp; have := Nat.odd_iff.mp ho; omega)
    (by dsimp; rw [show (a%8+b%8+c%8)%8 = (a+b+c)%8 by omega]; exact residue hd)
    (by dsimp; simpa only [Nat.add_mod_mod,Nat.mod_add_mod] using residue he)
    (by dsimp; simpa only [Nat.add_mod_mod,Nat.mod_add_mod] using residue hf)
  obtain ⟨rfl,hi|hj⟩ := hh
  · exact ⟨A,B,D,E,ha,hb,by simpa using hd,Or.inl (by simpa [hi] using he)⟩
  · exact ⟨A,B,D,F,ha,hb,by simpa using hd,Or.inr (by simpa [hj] using hf)⟩

#print axioms choose_side
end JSP546.Six
