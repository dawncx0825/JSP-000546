import JSP546.FiveCertificates
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-! Soundness of the finite projective sieve for five terms. -/
namespace JSP546.FiveSieve
open FourSieve

def Data (a d l : ℕ) (c x : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, i < 5 → a+i*d = c i * (x i)^l

private theorem char_ok {q l c x z : ℕ} [Fact q.Prime] (hl : 0 < l)
    (hd : l ∣ q-1) (u : ZMod q) (hz : (z : ZMod q) = u * (c * (x:ZMod q)^l)) :
    char q l c z = 0 ∨ char q l c z = (u^((q-1)/l)).val := by
  have h : char q l c z = ((u * ((c:ZMod q) * x)^l)^((q-1)/l)).val := by
    have h1 : u * ((c:ZMod q)*x)^l = (c:ZMod q)^(l-1) * z := by
      rw [hz, mul_pow, show (c:ZMod q)^l = (c:ZMod q)^(l-1) * c by
        rw [← pow_succ, Nat.sub_add_cancel hl]]
      ring
    rw [h1, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_pow, ZMod.val_natCast]
    unfold char
    rw [Nat.mod_mul_mod, ← Nat.pow_mod]
  have he : char q l c z = (u^((q-1)/l) * ((c:ZMod q) * x)^(q-1)).val := by
    rw [h, mul_pow, ← pow_mul, Nat.mul_div_cancel' hd]
  by_cases hx : (c:ZMod q)*x = 0
  · have hq : 1 < q := (Fact.out : q.Prime).one_lt
    left
    rw [he,hx,zero_pow (by omega : q-1 ≠ 0), mul_zero, ZMod.val_zero]
  · right
    rw [he,ZMod.pow_card_sub_one_eq_one hx,mul_one]

private theorem pair_ok {x y b : ℕ} (hx : x = 0 ∨ x = b) (hy : y = 0 ∨ y = b) :
    pair x y = true := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|hy <;> simp_all [pair]

private theorem good_ok {q l a d z t : ℕ} {c x : ℕ → ℕ} [Fact q.Prime]
    (hl : 0 < l) (hd : l ∣ q-1) (h : Data a d l c x)
    (u : ZMod q) (hz : (z : ZMod q) = u*a) (ht : (t : ZMod q) = u*d) :
    good5 q l c z t = true := by
  have hh (i : ℕ) (hi : i < 5) :
      char q l (c i) (z+i*t) = 0 ∨
      char q l (c i) (z+i*t) = (u^((q-1)/l)).val := by
    apply char_ok (x:=x i) hl hd u
    rw [← Nat.cast_pow, ← Nat.cast_mul, ← h i hi]
    push_cast
    rw [hz,ht]
    ring
  have h₀ := hh 0 (by decide)
  have h₁ := hh 1 (by decide)
  have h₂ := hh 2 (by decide)
  have h₃ := hh 3 (by decide)
  have h₄ := hh 4 (by decide)
  simp only [zero_mul,one_mul,add_zero] at h₀ h₁ h₂ h₃ h₄
  simp only [good5,pair_ok h₀ h₁,pair_ok h₀ h₂,pair_ok h₀ h₃,pair_ok h₀ h₄,
    pair_ok h₁ h₂,pair_ok h₁ h₃,pair_ok h₁ h₄,pair_ok h₂ h₃,pair_ok h₂ h₄,
    pair_ok h₃ h₄,Bool.and_self]

def item (d j : ℕ) (x : ℕ → ℕ) : ℕ :=
  if j < 5 then x j else if j = 5 then d else 1

private theorem local_dvd {q l a d j : ℕ} {c x : ℕ → ℕ} (hp : q.Prime)
    (hl : 0 < l) (hd : l ∣ q-1) (hc : a.Coprime d) (h : Data a d l c x)
    (hn : ¬q ∣ c j) (htest : check5 q l c j = true) :
    q ∣ item d j x := by
  let _ : Fact q.Prime := ⟨hp⟩
  rw [check5, Bool.and_eq_true, List.all_eq_true] at htest
  have hcase : ∃ (z t : ℕ) (u : ZMod q), u ≠ 0 ∧ (z:ZMod q) = u*a ∧
      (t:ZMod q) = u*d ∧ target5 j q z t = true := by
    by_cases hv : (d:ZMod q) = 0
    · have hu : (a:ZMod q) ≠ 0 := by
        intro e
        have dvd := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp e)
          ((ZMod.natCast_eq_zero_iff _ _).mp hv)
        rw [hc.gcd_eq_one] at dvd
        exact hp.not_dvd_one dvd
      have hz : ((1:ℕ):ZMod q) = (a:ZMod q)⁻¹*a := by rw [Nat.cast_one,inv_mul_cancel₀ hu]
      have ht : ((0:ℕ):ZMod q) = (a:ZMod q)⁻¹*d := by rw [hv, mul_zero,Nat.cast_zero]
      refine ⟨1,0,(a:ZMod q)⁻¹,inv_ne_zero hu,hz,ht,?_⟩
      simpa only [good_ok hl hd h _ hz ht, Bool.not_true, Bool.false_or] using htest.1
    · let z := (d:ZMod q)⁻¹*a
      have hz : (z.val:ZMod q) = (d:ZMod q)⁻¹*a := ZMod.natCast_zmod_val z
      have ht : ((1:ℕ):ZMod q) = (d:ZMod q)⁻¹*d := by rw [Nat.cast_one,inv_mul_cancel₀ hv]
      refine ⟨z.val,1,(d:ZMod q)⁻¹,inv_ne_zero hv,hz,ht,?_⟩
      simpa only [good_ok hl hd h _ hz ht, Bool.not_true, Bool.false_or] using
        htest.2 z.val (List.mem_range.mpr (ZMod.val_lt z))
  obtain ⟨z,t,u,hu,hz,ht,hj⟩ := hcase
  by_cases h4 : j < 5
  · simp only [target5,h4,ite_true,beq_iff_eq] at hj
    have h0 : ((↑(z+j*t : ℕ)) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_iff_mod_eq_zero.mpr hj)
    have hm : u * (↑(a+j*d : ℕ) : ZMod q) = 0 := by
      push_cast at h0 ⊢
      rw [hz,ht] at h0
      rw [← h0]
      ring
    have hv := (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp hm).resolve_left hu)
    rw [h j h4] at hv
    rw [item, ite_eq_left h4]
    exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hv).resolve_left hn)
  · by_cases he : j = 5
    · simp [target5,he] at hj
      rw [item, ite_eq_right h4, ite_eq_left he]
      rw [hj,Nat.cast_zero] at ht
      exact (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp ht.symm).resolve_left hu)
    · simp [target5,h4,he] at hj

private theorem product_dvd {l a d j : ℕ} {c x : ℕ → ℕ} (hl : 0 < l)
    (hc : a.Coprime d) (h : Data a d l c x) (qs : List ℕ)
    (hv : valid5 l c j qs = true) : product qs ∣ item d j x := by
  induction qs with
  | nil => exact one_dvd _
  | cons q qs ih =>
    simp only [valid5,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨⟨⟨hp,hd,hn,hg⟩,ht⟩,hv⟩ := hv
    exact hg.mul_dvd_of_dvd_of_dvd (local_dvd hp hl hd hc h hn ht) (ih hv)

theorem sieve_contradiction {l a d j : ℕ} {c x : ℕ → ℕ} {qs : List ℕ} (ha : 0 < a) (hd : 0 < d)
    (hl : 0 < l) (hc : a.Coprime d) (h : Data a d l c x)
    (hm : a+4*d < 4*bound l) (hb : d < bound l) (hs : cert5 l c j qs = true) : False := by
  rw [cert5,Bool.and_eq_true,decide_eq_true_eq] at hs
  have hdv := product_dvd hl hc h qs hs.1
  have hi := hs.2
  by_cases hj : j < 5
  · rw [ite_eq_left hj, ite_eq_left hj] at hi
    rw [item, ite_eq_left hj] at hdv
    have hx : 0 < x j := by
      by_contra! he
      have he' := h j hj
      rw [Nat.eq_zero_of_le_zero he, zero_pow hl.ne', mul_zero] at he'
      omega
    have ha' : 0 < c j := by
      by_contra! he
      have he' := h j hj
      rw [Nat.eq_zero_of_le_zero he, zero_mul] at he'
      omega
    have hle := (hi.trans (Nat.pow_le_pow_left (Nat.le_of_dvd hx hdv) l)).trans
      (Nat.le_mul_of_pos_left _ ha')
    rw [← h j hj] at hle
    have h3 := Nat.mul_le_mul_right d (show j ≤ 4 by omega)
    omega
  · by_cases he : j = 5
    · simp [item,he] at hdv hi
      exact hb.not_ge (hi.trans (Nat.le_of_dvd hd hdv))
    · simp only [item,hj,he,ite_false,pow_one] at hdv hi
      exact (by decide : ¬ (2:ℕ) ≤ 1) (hi.trans (Nat.le_of_dvd (by decide) hdv))

#print axioms sieve_contradiction
end JSP546.FiveSieve
