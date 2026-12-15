import JSP546.SixStep

namespace JSP546.PairTest

def good (A C B g h j : ℕ) : Prop :=
    (g=1 ∧ C/h=1 ∧ j=1) ∨ (A/g=1 ∧ C/h=1 ∧ B/j=1)

def res (n g x : ℕ) : Prop := x%n=0 ∨ x%n=g%n ∨ x%n=(4*g)%n
instance (n g x : ℕ) : Decidable (res n g x) := by unfold res; infer_instance

def possible (p n g w h u j v : ℕ) : Prop :=
  ∃ x y z : Fin n, res n g x.val ∧ res n w y.val ∧ res n h z.val ∧
    (x.val%p≠0 ∨ y.val%p≠0) ∧ (p=2 → (x.val+y.val)%2=1) ∧
    res n u (x.val+y.val+z.val) ∧ res n j (x.val+z.val) ∧ res n v (y.val+z.val)
instance (p n g w h u j v : ℕ) : Decidable (possible p n g w h u j v) := by
  unfold possible
  infer_instance

def valid (A C B : ℕ) : Prop :=
  ∀ g h j : ℕ, g ∣ A → h ∣ C → j ∣ B →
    possible 2 8 g (A/g) h (C/h) j (B/j) →
    possible 3 3 g (A/g) h (C/h) j (B/j) → good A C B g h j

lemma m3 (z : ℕ) : z^2%3 = 0 ∨ z^2%3 = 1 := by
  rw [Nat.pow_mod]; have : z%3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases z%3 <;> decide

lemma can {p n g w h u j v a b c : ℕ} (pn : (p=2 ∧ n=8) ∨ (p=3 ∧ n=3))
    (ha : ∃ x : ℕ, a=g*x^2) (hb : ∃ x : ℕ, b=w*x^2) (hc : ∃ x : ℕ, c=h*x^2)
    (hd : ∃ x : ℕ, a+b+c=u*x^2) (he : ∃ x : ℕ, a+c=j*x^2) (hf : ∃ x : ℕ, b+c=v*x^2)
    (hab : a.Coprime b) (ho : Odd (a+b)) : possible p n g w h u j v := by
  have hn : 0<n := by omega
  have hp : p.Prime := by rcases pn with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have aux {x z k : ℕ} (hz : ∃ r : ℕ, z=k*r^2) (hx : x%n=z%n) :
      res n k x := by
    obtain ⟨r,rfl⟩ := hz
    unfold res
    rw [hx,Nat.mul_mod]
    rcases pn with ⟨_,rfl⟩|⟨_,rfl⟩
    · rcases Five.square_mod r with hh|hh|hh <;> rw [hh] <;> simp [Nat.mul_comm]
    · rcases m3 r with hh|hh <;> rw [hh] <;> simp
  refine ⟨⟨a%n,Nat.mod_lt _ hn⟩,⟨b%n,Nat.mod_lt _ hn⟩,⟨c%n,Nat.mod_lt _ hn⟩,
    aux ha (Nat.mod_mod _ _),aux hb (Nat.mod_mod _ _),aux hc (Nat.mod_mod _ _),?_,?_,
    aux hd ?_,aux he ?_,aux hf ?_⟩
  · by_contra! hh
    dsimp at hh
    have ha' : p ∣ a := by rcases pn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
    have hb' : p ∣ b := by rcases pn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
    exact hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd ha' hb')
  · intro h2; dsimp
    have := Nat.odd_iff.mp ho
    rcases pn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  · dsimp; rcases pn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  · dsimp; simp only [Nat.mod_add_mod,Nat.add_mod_mod]
  · dsimp; simp only [Nat.mod_add_mod,Nat.add_mod_mod]

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
lemma valid_15 : valid 1 14 15 := by
  intro g h j hg hh hj
  have hgb := Nat.le_of_dvd (by decide : 0 < 1) hg
  have cg : g=1 :=
    (show ∀ x : Fin 2, x.val ∣ 1 → x.val=1 by decide) ⟨g,by omega⟩ hg
  have hhb := Nat.le_of_dvd (by decide : 0 < 14) hh
  have ch : h=1 ∨ h=2 ∨ h=7 ∨ h=14 :=
    (show ∀ x : Fin 15, x.val ∣ 14 → x.val=1 ∨ x.val=2 ∨ x.val=7 ∨ x.val=14 by decide) ⟨h,by omega⟩ hh
  have hjb := Nat.le_of_dvd (by decide : 0 < 15) hj
  have cj : j=1 ∨ j=3 ∨ j=5 ∨ j=15 :=
    (show ∀ x : Fin 16, x.val ∣ 15 → x.val=1 ∨ x.val=3 ∨ x.val=5 ∨ x.val=15 by decide) ⟨j,by omega⟩ hj
  rcases cg with rfl <;>
    rcases ch with rfl|rfl|rfl|rfl <;>
    rcases cj with rfl|rfl|rfl|rfl <;>
    unfold good <;> decide +kernel

lemma valid_10 : valid 3 7 10 := by
  intro g h j hg hh hj
  have hgb := Nat.le_of_dvd (by decide : 0 < 3) hg
  have cg : g=1 ∨ g=3 :=
    (show ∀ x : Fin 4, x.val ∣ 3 → x.val=1 ∨ x.val=3 by decide) ⟨g,by omega⟩ hg
  have hhb := Nat.le_of_dvd (by decide : 0 < 7) hh
  have ch : h=1 ∨ h=7 :=
    (show ∀ x : Fin 8, x.val ∣ 7 → x.val=1 ∨ x.val=7 by decide) ⟨h,by omega⟩ hh
  have hjb := Nat.le_of_dvd (by decide : 0 < 10) hj
  have cj : j=1 ∨ j=2 ∨ j=5 ∨ j=10 :=
    (show ∀ x : Fin 11, x.val ∣ 10 → x.val=1 ∨ x.val=2 ∨ x.val=5 ∨ x.val=10 by decide) ⟨j,by omega⟩ hj
  rcases cg with rfl|rfl <;>
    rcases ch with rfl|rfl <;>
    rcases cj with rfl|rfl|rfl|rfl <;>
    unfold good <;> decide +kernel

#print axioms valid_15
#print axioms valid_10
end JSP546.PairTest
