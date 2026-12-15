import JSP546.SexticBound
import JSP546.SexticNorm

/-! Class number one by a short table of products of principal ideals. -/
namespace JSP546.Sextic
open NumberField Ideal
noncomputable section
set_option maxHeartbeats 1600000

private lemma conj_data {R : Type*} [CommRing R] (x : R) (hx : x^6-3*x^3+3=0) :
    let y := x^4-2*x
    let z := x-x^4
    y^6-3*y^3+3=0 ∧ z^6-3*z^3+3=0 ∧
    genSeven x * genSeven y * genSeven z = 1+x^3 ∧
    genThirteen x * genThirteen y * genThirteen z = 5-x^3 := by
  let y := x^4-2*x
  let z := x-x^4
  have hy : y^3=x^3 := by
    unfold y
    linear_combination (x^6-3*x^3)*hx
  have hz : z^3=x^3 := by
    unfold z
    linear_combination (-x^6)*hx
  have he (v : R) (hv : v^3=x^3) : v^6-3*v^3+3=0 := by
    rw [show 6=3*2 from rfl,pow_mul,hv,←pow_mul]
    exact hx
  refine ⟨he y hy,he z hz,?_,?_⟩
  · unfold genSeven
    linear_combination (-x^2-x^3)*hx
  · unfold genThirteen
    rw [hy,hz]
    linear_combination (-2 + 3*x^2 + 2*x^3 - 3*x^4 - 9*x^5 - 7*x^6 + 6*x^7 +
      10*x^8 + 3*x^9 - 4*x^10 - 5*x^11 + x^13 + x^14)*hx

private lemma hit {J : Ideal (𝓞 K)} (hm : J.IsMaximal)
    (a b c : 𝓞 K) {p : ℤ} (hp : p.natAbs.Prime)
    (ha : Algebra.norm ℤ a = p) (hb : Algebra.norm ℤ b = p) (hc : Algebra.norm ℤ c = p)
    (h : a*b*c ∈ J) : Submodule.IsPrincipal J := by
  rcases hm.isPrime.mem_or_mem h with h'|h'
  · rcases hm.isPrime.mem_or_mem h' with h''|h''
    · exact principal_by_norm hm h'' (ha.symm ▸ hp)
    · exact principal_by_norm hm h'' (hb.symm ▸ hp)
  · exact principal_by_norm hm h' (hc.symm ▸ hp)

private lemma seven {J : Ideal (𝓞 K)} (hm : J.IsMaximal) (h : 1+beta^3 ∈ J) :
    Submodule.IsPrincipal J := by
  obtain ⟨hy,hz,h7,_⟩ := conj_data beta Pbeta
  rw [← h7] at h
  exact hit hm _ _ _ (by decide : (7:ℤ).natAbs.Prime)
    (norms beta Pbeta).1 (norms _ hy).1 (norms _ hz).1 h

private lemma thirteen {J : Ideal (𝓞 K)} (hm : J.IsMaximal) (h : 5-beta^3 ∈ J) :
    Submodule.IsPrincipal J := by
  obtain ⟨hy,hz,_,h13⟩ := conj_data beta Pbeta
  rw [← h13] at h
  exact hit hm _ _ _ (by decide : (13:ℤ).natAbs.Prime)
    (norms beta Pbeta).2 (norms _ hy).2 (norms _ hz).2 h

private lemma small (J : Ideal (𝓞 K)) (hm : J.IsMaximal) (hb : beta ∉ J)
    (hs : absNorm J=5 ∨ absNorm J=7 ∨ absNorm J=11 ∨ absNorm J=13) :
    Submodule.IsPrincipal J := by
  have hne : absNorm J ≠ 0 := by omega
  let : Finite (𝓞 K ⧸ J) := (Ideal.absNorm_ne_zero_iff J).mp hne
  let := Fintype.ofFinite (𝓞 K ⧸ J)
  let := Ideal.Quotient.field J
  let x := Ideal.Quotient.mk J beta
  have e : x^6-3*x^3+3=0 := by
    simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero] using
      congrArg (Ideal.Quotient.mk J) Pbeta
  have hxn : x ≠ 0 := fun h => hb (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hcard : absNorm J = Fintype.card (𝓞 K ⧸ J) := Nat.card_eq_fintype_card (α:=𝓞 K ⧸ J)
  have hchar : (absNorm J : 𝓞 K ⧸ J) = 0 := by
    simpa only [map_natCast] using (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.absNorm_mem J))
  have hxq := FiniteField.pow_card_sub_one_eq_one x hxn
  rw [←hcard] at hxq
  by_cases hseven : absNorm J = 7
  · have hp : (7:𝓞 K ⧸ J) = 0 := by rw [hseven] at hchar; exact hchar
    have he : x^6=1 := by rw [hseven] at hxq; exact hxq
    apply seven hm
    apply (Ideal.Quotient.eq_zero_iff_mem (I:=J)).mp
    rw [map_add,map_one,map_pow]
    change 1+x^3=0
    linear_combination 5*he - 5*e + (3-2*x^3)*hp
  by_cases hthirteen : absNorm J = 13
  · have hp : (13:𝓞 K ⧸ J) = 0 := by rw [hthirteen] at hchar; exact hchar
    have he : x^12=1 := by rw [hthirteen] at hxq; exact hxq
    apply thirteen hm
    apply (Ideal.Quotient.eq_zero_iff_mem (I:=J)).mp
    rw [map_sub,map_ofNat,map_pow]
    change 5-x^3=0
    linear_combination 10*he - 10*(6+3*x^3+x^6)*e + (15-7*x^3)*hp
  exfalso
  let z := x^3-2
  have hz : z^3=1 := by unfold z; linear_combination (x^3-3)*e
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  have hpow := FiniteField.pow_card_sub_one_eq_one z hn
  rw [←hcard] at hpow
  have hg : Nat.gcd 3 (absNorm J-1) = 1 := by
    rcases (show absNorm J=5 ∨ absNorm J=11 by omega) with h|h <;> rw [h] <;> decide
  have h1 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hz) (orderOf_dvd_of_pow_eq_one hpow)
  rw [hg] at h1
  have hz1 : x^3-2 = 1 := by simpa only [pow_one] using orderOf_dvd_iff_pow_eq_one.mp h1
  have h0 : x^6=0 := by linear_combination (3-2*x^3)*hz1 + 3*e
  exact pow_ne_zero 6 hxn h0

theorem pid : IsPrincipalIdealRing (𝓞 K) := pid_of_small small

#print axioms pid
end
end JSP546.Sextic
