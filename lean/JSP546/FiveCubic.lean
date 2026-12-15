import JSP546.FiveSound
import JSP546.LastCube

namespace JSP546.FiveSieve
open Finset

private def pattern (c : ℕ → ℕ) : Prop :=
  (c 0=9 ∧ c 2=2 ∧ c 4=4) ∨ (c 4=9 ∧ c 2=2 ∧ c 0=4) ∨
  (c 1=36 ∧ c 2=1 ∧ c 4=3) ∨ (c 3=36 ∧ c 2=1 ∧ c 0=3) ∨
  (c 0=2 ∧ c 1=1 ∧ c 2=2) ∨ (c 0=1 ∧ c 1=1 ∧ c 2=1 ∧ c 3=1)

private instance (c : ℕ → ℕ) : Decidable (pattern c) := by unfold pattern; infer_instance

private def possible (c : ℕ → ℕ) : Prop :=
  ∃ a d : Fin 7, (a.val≠0 ∨ d.val≠0) ∧
    ∀ i : Fin 5, let r := (a.val+i.val*d.val)%7
                 r=0 ∨ r=c i.val%7 ∨ r=c i.val*6%7

private instance (c : ℕ → ℕ) : Decidable (possible c) := by unfold possible; infer_instance

set_option maxHeartbeats 5000000 in
private lemma cubic_test : ∀ r s : Fin 6,
    possible (row5 3 r.val s.val) → pattern (row5 3 r.val s.val) := by decide +kernel

theorem five_data {a d y l : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d)
    (hl : 2 ≤ l) (eq : block a d 4 = y^l) :
    ∃ (r s : Fin 6) (x : ℕ → ℕ), Data a d l (row5 l r.val s.val) x := by
  obtain ⟨J,x,hJ,hx⟩ := peak_coeffs ha hd hc hl eq
  refine ⟨⟨J 2,Nat.lt_succ_of_le (hJ 2)⟩,⟨J 3,Nat.lt_succ_of_le (hJ 3)⟩,x,?_⟩
  intro i hi
  have h := hx i (by omega)
  have hpr : ((range (4+1)).filter Nat.Prime) = {2,3} := by decide
  rw [hpr] at h
  simpa only [row5,prod_insert (show (2:ℕ) ∉ ({3}:Finset ℕ) by decide),
    prod_singleton] using h

private theorem poss {a d : ℕ} {c x : ℕ → ℕ} (hc : a.Coprime d)
    (h : Data a d 3 c x) : possible c := by
  refine ⟨⟨a%7,Nat.mod_lt _ (by decide)⟩,⟨d%7,Nat.mod_lt _ (by decide)⟩,?_,?_⟩
  · by_contra! hh
    have h' := Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr hh.1) (Nat.dvd_iff_mod_eq_zero.mpr hh.2)
    rw [hc.gcd_eq_one] at h'
    exact (by decide : ¬7 ∣ 1) h'
  · intro i
    dsimp
    rw [Nat.mod_add_mod,Nat.add_mod,Nat.mul_mod_mod,← Nat.add_mod,h i.val i.isLt,Nat.mul_mod]
    have hh : (x i.val)^3%7=0 ∨ (x i.val)^3%7=1 ∨ (x i.val)^3%7=6 := by
      rw [Nat.pow_mod]
      exact (show ∀ j : Fin 7, j.val^3%7=0 ∨ j.val^3%7=1 ∨ j.val^3%7=6 by decide)
        ⟨_,Nat.mod_lt _ (by decide)⟩
    rcases hh with hh|hh|hh <;> simp [hh]

private theorem cop {a d i j u v b c : ℕ} (hc : a.Coprime d)
    (hij : i+2=j ∨ j+2=i) (hx : a+i*d=b*u^3) (hy : a+j*d=c*v^3) :
    IsCoprime (u:ℤ) (-(v:ℤ)) := by
  let g := u.gcd v
  have hu : g^3 ∣ a+i*d := hx ▸ dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left u v) 3) _
  have hv : g^3 ∣ a+j*d := hy ▸ dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right u v) 3) _
  have hg : g^3 ∣ 2 := by
    rcases hij with h|h
    · simpa only [show j-i=2 by omega] using common_dvd_gap hc hv hu
    · simpa only [show i-j=2 by omega] using common_dvd_gap hc hu hv
  have h1 : g=1 := by
    have hm := Nat.le_of_dvd (by decide : 0<2) hg
    have hle : g ≤ 1 := by
      by_contra! h
      have := Nat.pow_le_pow_left (show 2 ≤ g by omega) 3
      omega
    interval_cases g <;> first | rfl | simp_all
  exact Int.isCoprime_iff_nat_coprime.mpr (by simpa using (show Nat.Coprime u v from h1))

private theorem first {x z u : ℕ} (hx : 0<x) (hc : IsCoprime (z:ℤ) (-(u:ℤ)))
    (he : 9*x^3+4*u^3=4*z^3) :
    ∃ a b c : ℤ, IsCoprime a b ∧ c ≠ 0 ∧ a^3+b^3=18*c^3 := by
  obtain ⟨v,hv⟩ := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ x^3 by omega)
  rw [hv,mul_pow] at he
  refine ⟨z,-(u:ℤ),v,hc,by exact_mod_cast (show v≠0 by omega),?_⟩
  have h : 9*(2^3*(v:ℤ)^3)+4*(u:ℤ)^3=4*(z:ℤ)^3 := by exact_mod_cast he
  linarith

private theorem second {x z w : ℕ} (hx : 0<x) (hc : IsCoprime (z:ℤ) (-(w:ℤ)))
    (he : z^3=w^3+24*x^3) : False := by
  apply CubeThree.descent hc (show (2:ℤ)*x≠0 by positivity)
  have h : (z:ℤ)^3=(w:ℤ)^3+24*(x:ℤ)^3 := by exact_mod_cast he
  linarith

theorem cubic_reduction {a d y : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d)
    (eq : block a d 4 = y^3) :
    ∃ a b c : ℤ, IsCoprime a b ∧ c ≠ 0 ∧ a^3+b^3=18*c^3 := by
  obtain ⟨r,s,x,h⟩ := five_data ha hd hc (by decide) eq
  have g := cubic_test r s (poss hc h)
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have hp (i : ℕ) (hi : i<5) : 0<x i := by
    by_contra! h'
    have h'' := h i hi
    rw [Nat.eq_zero_of_le_zero h',zero_pow (by decide : 3≠0),mul_zero] at h''
    omega
  have cr := cop hc (Or.inl (by decide : 2+2=4)) h2 h4
  have cl := cop hc (Or.inr (by decide : 0+2=2)) h2 h0
  simp only [zero_mul,add_zero,one_mul] at h0 h1
  rcases g with ⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w,t⟩
  · rw [u] at h0; rw [v] at h2; rw [w] at h4
    exact first (hp 0 (by decide)) cr (by omega)
  · rw [u] at h4; rw [v] at h2; rw [w] at h0
    exact first (hp 4 (by decide)) cl (by omega)
  · rw [u] at h1; rw [v] at h2; rw [w] at h4
    exact (second (hp 1 (by decide)) cr (by omega)).elim
  · rw [u] at h3; rw [v] at h2; rw [w] at h0
    exact (second (hp 3 (by decide)) cl (by omega)).elim
  · rw [u] at h0; rw [v] at h1; rw [w] at h2
    exact (fermatLastTheoremThree (x 0) (x 2) (x 1) (hp 0 (by decide)).ne'
      (hp 2 (by decide)).ne' (hp 1 (by decide)).ne' (by omega)).elim
  · rw [u] at h0; rw [v] at h1; rw [w] at h2; rw [t] at h3
    exact (four_pure_cubes hd hc ⟨_,_,_,_,h0,h1,h2,h3⟩).elim

#print axioms cubic_reduction
end JSP546.FiveSieve
