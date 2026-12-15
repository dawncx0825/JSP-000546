import JSP546.CubePacket
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
namespace JSP546.CubeMap
open FourSieve

def Aligned (s : Slope) (A d : ℕ) := ∀ i < 8, ∃ x : ℕ, coeff s i^2*(A+i*d)=x^3

private theorem good_ok {q A d z t : ℕ} {s : Slope} [Fact q.Prime]
    (hd : 3 ∣ q-1) (h : Aligned s A d)
    (u : ZMod q) (hz : (z : ZMod q) = u*A) (ht : (t : ZMod q) = u*d) :
    good s q z t = true := by
  have hh (i : ℕ) (hi : i < 8) :
      char q 3 (coeff s i) (z+i*t) = 0 ∨
      char q 3 (coeff s i) (z+i*t) = (u^((q-1)/3)).val := by
    obtain ⟨x,hx⟩ := h i hi
    have e : char q 3 (coeff s i) (z+i*t) = ((u * (x:ZMod q)^3)^((q-1)/3)).val := by
      have e1 : u * (x:ZMod q)^3 = (coeff s i:ZMod q)^2 * (↑(z+i*t:ℕ):ZMod q) := by
        rw [← Nat.cast_pow, ← hx]
        push_cast
        rw [hz,ht]
        ring
      rw [e1, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_pow, ZMod.val_natCast]
      unfold char
      rw [Nat.mod_mul_mod, ← Nat.pow_mod]
    rw [e,mul_pow,← pow_mul,Nat.mul_div_cancel' hd]
    by_cases hx' : (x:ZMod q)=0
    · have hq : 1 < q := (Fact.out : q.Prime).one_lt
      left
      rw [hx',zero_pow (by omega : q-1 ≠ 0), mul_zero,ZMod.val_zero]
    · right
      rw [ZMod.pow_card_sub_one_eq_one hx',mul_one]
  simp only [good,List.all_eq_true,List.mem_range]
  intro i hi j hj
  rcases hh i hi with hi|hi <;> rcases hh j (by omega) with hj|hj <;> simp [pair,hi,hj]

private theorem one_prime {q A d E : ℕ} {s : Slope} (hp : q.Prime)
    (hd : 3 ∣ q-1) (hc : A.Coprime d) (h : Aligned s A d)
    (he : E+s.r*d=s.h*A+s.l*d) (hcheck : test s q = true) : q ∣ E := by
  let _ : Fact q.Prime := ⟨hp⟩
  rw [test, Bool.and_eq_true, List.all_eq_true] at hcheck
  have hcase : ∃ (z t : ℕ) (u : ZMod q), u ≠ 0 ∧ (z:ZMod q) = u*A ∧
      (t:ZMod q) = u*d ∧ target s q z t = true := by
    by_cases hv : (d:ZMod q) = 0
    · have hu : (A:ZMod q) ≠ 0 := by
        intro e
        have dvd := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp e)
          ((ZMod.natCast_eq_zero_iff _ _).mp hv)
        rw [hc.gcd_eq_one] at dvd
        exact hp.not_dvd_one dvd
      have hz : ((1:ℕ):ZMod q) = (A:ZMod q)⁻¹*A := by rw [Nat.cast_one,inv_mul_cancel₀ hu]
      have ht : ((0:ℕ):ZMod q) = (A:ZMod q)⁻¹*d := by rw [hv, mul_zero,Nat.cast_zero]
      refine ⟨1,0,(A:ZMod q)⁻¹,inv_ne_zero hu,hz,ht,?_⟩
      simpa only [good_ok hd h _ hz ht, Bool.not_true, Bool.false_or] using hcheck.1
    · let z := (d:ZMod q)⁻¹*A
      have hz : (z.val:ZMod q) = (d:ZMod q)⁻¹*A := ZMod.natCast_zmod_val z
      have ht : ((1:ℕ):ZMod q) = (d:ZMod q)⁻¹*d := by rw [Nat.cast_one,inv_mul_cancel₀ hv]
      refine ⟨z.val,1,(d:ZMod q)⁻¹,inv_ne_zero hv,hz,ht,?_⟩
      simpa only [good_ok hd h _ hz ht, Bool.not_true, Bool.false_or] using
        hcheck.2 z.val (List.mem_range.mpr (ZMod.val_lt z))
  obtain ⟨z,t,u,hu,hz,ht,hj⟩ := hcase
  rw [target,beq_iff_eq] at hj
  have e : (↑(s.h*z+s.l*t:ℕ):ZMod q) = (↑(s.r*t:ℕ):ZMod q) := by
    apply ZMod.val_injective
    simpa only [ZMod.val_natCast] using hj
  have e' := congrArg (fun n : ℕ => (n:ZMod q)) he
  push_cast at e e'
  rw [hz,ht] at e
  have e0 : u*(E:ZMod q) = 0 := by
    rw [eq_sub_iff_add_eq.mpr e']
    calc
      _ = ((s.h:ZMod q)*(u*A)+s.l*(u*d))-s.r*(u*d) := by ring
      _ = 0 := sub_eq_zero.mpr e
  exact (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp e0).resolve_left hu)

theorem packet_dvd {A d E : ℕ} {s : Slope} (hc : A.Coprime d) (h : Aligned s A d)
    (he : E+s.r*d=s.h*A+s.l*d) {ps : List ℕ} (hcheck : packet s ps = true) :
    ps.prod ∣ E := by
  induction ps with
  | nil => exact one_dvd _
  | cons p ps ih =>
    simp only [packet,Bool.and_eq_true,decide_eq_true_eq] at hcheck
    obtain ⟨⟨⟨hp,hd,hg⟩,ht⟩,hv⟩ := hcheck
    exact hg.mul_dvd_of_dvd_of_dvd (one_prime hp hd hc h he ht) (ih hv)

#print axioms packet_dvd
end JSP546.CubeMap
