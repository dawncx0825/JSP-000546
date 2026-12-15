import JSP546.DistanceChecks
import JSP546.Mass
import Mathlib.FieldTheory.Finite.Basic

/-! A projective sieve for pure powers and for distance coefficients. -/
namespace JSP546.Distance
open FourSieve

def Data (a d l j : ℕ) : Prop :=
  ∀ i ≤ 5, i ≠ j → ∃ x : ℕ, a+i*d = coeff j i * x^l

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

private theorem good_ok {q l a d z t j : ℕ} [Fact q.Prime]
    (hl : 5 ≤ l) (hd : l ∣ q-1) (h : Data a d l j)
    (u : ZMod q) (hz : (z : ZMod q) = u*a) (ht : (t : ZMod q) = u*d) :
    good6 q l j z t = true := by
  have hh (i : ℕ) (hi : i ≤ 5) :
      char q l (coeff j i) (z+i*t) = 0 ∨
      char q l (coeff j i) (z+i*t) = (u^((q-1)/l)).val := by
    by_cases he : i = j
    · subst j
      have hq : 1 < q := (Fact.out : q.Prime).one_lt
      have he' := Nat.div_pos (Nat.le_of_dvd (by omega) hd) (by omega)
      left
      simp [char,coeff,show i≠11 by omega,zero_pow (by omega : l-1 ≠ 0),zero_pow he'.ne']
    obtain ⟨x,hx⟩ := h i hi he
    apply char_ok (x:=x) (by omega) hd u
    rw [← Nat.cast_pow, ← Nat.cast_mul, ← hx]
    push_cast
    rw [hz,ht]
    ring
  have h₀ := hh 0 (by decide)
  have h₁ := hh 1 (by decide)
  have h₂ := hh 2 (by decide)
  have h₃ := hh 3 (by decide)
  have h₄ := hh 4 (by decide)
  have h₅ := hh 5 (by decide)
  simp only [zero_mul,one_mul,add_zero] at h₀ h₁
  simp only [good6,pair_ok h₀ h₁,pair_ok h₀ h₂,pair_ok h₀ h₃,pair_ok h₀ h₄,pair_ok h₀ h₅,
    pair_ok h₁ h₂,pair_ok h₁ h₃,pair_ok h₁ h₄,pair_ok h₁ h₅,
    pair_ok h₂ h₃,pair_ok h₂ h₄,pair_ok h₂ h₅,
    pair_ok h₃ h₄,pair_ok h₃ h₅,
    pair_ok h₄ h₅,Bool.and_self]

def item (a d j : ℕ) := if j=11 then d else a+j*d

private theorem local_dvd {q l a d j : ℕ} (hp : q.Prime)
    (hl : 5 ≤ l) (hd : l ∣ q-1) (hc : a.Coprime d) (h : Data a d l j)
    (htest : test q l j = true) : q ∣ item a d j := by
  let _ : Fact q.Prime := ⟨hp⟩
  rw [test, Bool.and_eq_true, List.all_eq_true] at htest
  have hcase : ∃ (z t : ℕ) (u : ZMod q), u ≠ 0 ∧ (z:ZMod q) = u*a ∧
      (t:ZMod q) = u*d ∧ hit j q z t = true := by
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
  by_cases he : j=11
  · simp [hit,he] at hj
    rw [item,ite_eq_left he]
    rw [hj,Nat.cast_zero] at ht
    exact (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp ht.symm).resolve_left hu)
  · simp only [hit,he,ite_false,beq_iff_eq] at hj
    have h0 : ((↑(z+j*t : ℕ)) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_iff_mod_eq_zero.mpr hj)
    have hm : u * (↑(a+j*d : ℕ) : ZMod q) = 0 := by
      push_cast at h0 ⊢
      rw [hz,ht] at h0
      rw [← h0]
      ring
    rw [item,ite_eq_right he]
    exact (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp hm).resolve_left hu)

private theorem lift {q l a d j y n : ℕ} (hp : q.Prime) (ha : 0<a)
    (hl : 5 ≤ l) (hc : a.Coprime d) (hB : block a d n = y^l)
    (hq : n<q) (hj : j=11 ∨ j≤n) (h : q ∣ item a d j) :
    q^expn l j ∣ item a d j := by
  by_cases he : j=11
  · simpa [expn,he] using h
  have hle := hj.resolve_left he
  rw [item,ite_eq_right he] at h ⊢
  rw [expn,ite_eq_right he]
  have hmem : q ∈ (block a d n).primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp,h.trans (Finset.dvd_prod_of_mem (fun i => a+i*d)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))),(block_pos ha d n).ne'⟩
  have hpk := peak_large ha hc hB hmem hq
  obtain ⟨i,hi,hi'⟩ := peak_witness a d n q
  rw [hi'] at hpk
  have hpow := (hp.pow_dvd_iff_le_factorization (by omega : a+i*d ≠ 0)).mpr hpk
  have hiq := (dvd_pow_self q (by omega : l≠0)).trans hpow
  have h1 := Nat.eq_zero_of_dvd_of_lt (common_dvd_gap hc h hiq) (by omega)
  have h2 := Nat.eq_zero_of_dvd_of_lt (common_dvd_gap hc hiq h) (by omega)
  rwa [show j=i by omega]

private theorem product_dvd {l a d j y n : ℕ} (ha : 0<a) (hc : a.Coprime d)
    (hl : 5 ≤ l) (hn : n≤10) (hj : j=11 ∨ j≤n) (hB : block a d n = y^l)
    (h : Data a d l j) (qs : List ℕ) (hv : valid l j qs = true) :
    (product qs)^expn l j ∣ item a d j := by
  induction qs with
  | nil => simp [product]
  | cons q qs ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨⟨⟨hp,hd,hn',hg⟩,ht⟩,hv⟩ := hv
    rw [product,mul_pow]
    exact ((hg.pow_left _).pow_right _).mul_dvd_of_dvd_of_dvd
      (lift hp ha hl hc hB (by omega) hj (local_dvd hp hl hd hc h ht)) (ih hv)

private theorem pure_high {l a d : ℕ} (hl : 17 ≤ l) (ha : 0<a) (hd : 0<d)
    (hM : a+5*d < limit l) (h : Data a d l 11) : False := by
  obtain ⟨x,hx⟩ := h 4 (by decide) (by decide)
  obtain ⟨y,hy⟩ := h 5 (by decide) (by decide)
  simp only [coeff,ite_true,one_mul] at hx hy
  rw [limit,ite_eq_right (by omega)] at hM
  have hx' : x < 34 := by
    by_contra! he
    have := (Nat.pow_le_pow_right (by decide : 0 < 34) hl).trans (Nat.pow_le_pow_left he l)
    have : 2^86 < (34:ℕ)^17 := by decide
    omega
  have hxy : x < y := by
    by_contra! he
    have := Nat.pow_le_pow_left he l
    omega
  have hpow : 5*33^l ≤ 4*34^l := by
    rw [show l=17+(l-17) by omega,pow_add,pow_add,←mul_assoc,←mul_assoc]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
  have hc := Nat.mul_le_mul_right (x^l) hpow
  have hu := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (show 34*x ≤ 33*y by omega) l)
  rw [mul_pow,mul_pow] at hu
  have ht := Nat.mul_lt_mul_of_pos_left (show 4*y^l < 5*x^l by omega)
    (show 0 < (33:ℕ)^l by positivity)
  linarith only [hc,hu,ht]

private theorem covered {l : ℕ} (hl : 5≤l) (hp : l.Prime) (hu : l≤31) :
    passed l = true := by
  have table : ∀ i : Fin 32, 5 ≤ i.val → i.val.Prime →
      i.val=5 ∨ i.val=7 ∨ i.val=11 ∨ i.val=13 ∨ i.val=17 ∨ i.val=19 ∨
      i.val=23 ∨ i.val=29 ∨ i.val=31 := by decide +kernel
  have h : l=5 ∨ l=7 ∨ l=11 ∨ l=13 ∨ l=17 ∨ l=19 ∨ l=23 ∨ l=29 ∨ l=31 :=
    table ⟨l,by omega⟩ hl hp
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pass5
  · exact pass7
  · exact pass11
  · exact pass13
  · exact pass17
  · exact pass19
  · exact pass23
  · exact pass29
  · exact pass31

theorem false_of_data {a d y n l j : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d)
    (hl : 5≤l) (hp : l.Prime) (hu : l≤31) (hn : 5≤n) (hn' : n≤10)
    (M : a+n*d < limit l) (hb : block a d n = y^l) (hj : j=11 ∨ j≤n)
    (h : Data a d l j) : False := by
  have hrow := covered hl hp hu
  rw [passed,List.all_eq_true] at hrow
  have hw := hrow j (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true,decide_eq_true_eq] at hw
  rcases hw with ⟨h17,rfl⟩|hw
  · exact pure_high h17 ha hd
      ((Nat.add_le_add_left (Nat.mul_le_mul_right d hn) a).trans_lt M) h
  rw [cert,Bool.and_eq_true,decide_eq_true_eq] at hw
  have hdv := product_dvd ha hc hl hn' hj hb h _ hw.1
  have hpos : 0 < item a d j := by unfold item; split <;> omega
  have hbound : item a d j ≤ a+n*d := by
    unfold item
    split_ifs with he
    · have := Nat.mul_le_mul_right d hn
      omega
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hj.resolve_left he)) _
  exact M.not_ge ((hw.2.trans (Nat.le_of_dvd hpos hdv)).trans hbound)

end JSP546.Distance

namespace JSP546
theorem high_distance {a d y n l j : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d)
    (hl : 5≤l) (hp : l.Prime) (hu : l≤31) (hn : 5≤n) (hn' : n≤10)
    (M : a+n*d < if l=5 then 2^129 else 2^86) (hb : block a d n = y^l)
    (hj : j≤n+1)
    (h : ∀ i ≤ n, i≠j → ∃ x : ℕ, a+i*d = (if j=n+1 then 1 else Nat.dist i j)*x^l) :
    False := by
  by_cases he : j=n+1
  · refine Distance.false_of_data (j:=11) ha hd hc hl hp hu hn hn' M hb (Or.inl rfl) ?_
    intro i hi _
    simpa only [Distance.coeff,ite_true,ite_eq_left he] using h i (by omega) (by omega)
  · refine Distance.false_of_data (j:=j) ha hd hc hl hp hu hn hn' M hb (Or.inr (by omega)) ?_
    intro i hi hne
    simpa only [Distance.coeff,ite_eq_right he,ite_eq_right (by omega : j≠11)] using
      h i (by omega) hne
#print axioms high_distance
end JSP546
