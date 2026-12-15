import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-! Projective directions for the power-residue sieve. -/
namespace JSP546.High

private theorem char_ratio {q l c b r s z : ℕ} [Fact q.Prime] (hl : 2≤l)
    (hlq : l ∣ q-1) (hc : ¬q∣c) (ha : (c:ZMod q)*r^l ≠ 0)
    (he : (c:ZMod q)*r^l*z=b*(s:ZMod q)^l) :
    z%q=0 ∨ ((c^(l-1)%q*b%q)^((q-1)/l))%q=(z%q)^((q-1)/l)%q := by
  by_cases hz : (z:ZMod q)=0
  · exact .inl (Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ _).mp hz))
  right
  have hcn : (c:ZMod q)≠0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr hc
  have hr : (r:ZMod q)≠0 := by
    intro h'
    rw [h',zero_pow (by omega : l≠0),mul_zero] at ha
    contradiction
  have hs : (s:ZMod q)≠0 := by
    intro h'
    rw [h',zero_pow (by omega : l≠0),mul_zero] at he
    exact mul_ne_zero ha hz he
  have h' : ((c:ZMod q)^(l-1)*b)*s^l=z*((c:ZMod q)*r)^l := by
    rw [mul_assoc,←he,mul_pow,show (c:ZMod q)^l=(c:ZMod q)^(l-1)*c by
      rw [← pow_succ,Nat.sub_add_cancel (by omega : 1≤l)]]
    ring
  have hv := congrArg (fun x : ZMod q => x^((q-1)/l)) h'
  rw [mul_pow,mul_pow (z:ZMod q),←pow_mul,←pow_mul ((c:ZMod q)*r),Nat.mul_div_cancel' hlq,
    ZMod.pow_card_sub_one_eq_one hs,ZMod.pow_card_sub_one_eq_one (mul_ne_zero hcn hr),
    mul_one,mul_one] at hv
  rw [← Nat.cast_pow,← Nat.cast_mul,← Nat.cast_pow,← Nat.cast_pow] at hv
  have hv' := congrArg ZMod.val hv
  rw [ZMod.val_natCast,ZMod.val_natCast] at hv'
  rw [Nat.mod_mul_mod, ← Nat.pow_mod,← Nat.pow_mod]
  exact hv'

theorem direction {a d q l k : ℕ} {c x : ℕ→ℕ}
    (hc : a.Coprime d) (hq : q.Prime) (hl : 2≤l) (hlq : l ∣ q-1) (hk : 2≤k)
    (h : ∀ i<k, a+i*d=c i*(x i)^l) (hqc : ∀ i<k, ¬q∣c i) :
    (∃ t<q, ∀ i<k, (1+i*t)%q=0 ∨
      ((c 0^(l-1)%q*c i%q)^((q-1)/l))%q=((1+i*t)%q)^((q-1)/l)%q) ∨
    (∀ i<k, i%q=0 ∨ ((c 1^(l-1)%q*c i%q)^((q-1)/l))%q=(i%q)^((q-1)/l)%q) := by
  let _ : Fact q.Prime := ⟨hq⟩
  have h' (i : ℕ) (hi : i<k) :
      (a:ZMod q)+i*d=(c i:ZMod q)*(x i:ZMod q)^l := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow] using
      congrArg (fun n : ℕ => (n:ZMod q)) (h i hi)
  by_cases ha : (a:ZMod q)=0
  · right
    have hd : (d:ZMod q)≠0 := by
      intro e
      have hu := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp ha)
        ((ZMod.natCast_eq_zero_iff _ _).mp e)
      rw [hc.gcd_eq_one] at hu
      exact hq.not_dvd_one hu
    have h1 := h' 1 (by omega)
    rw [ha,Nat.cast_one,one_mul,zero_add] at h1
    intro i hi
    apply char_ratio (r:=x 1) (s:=x i) hl hlq (hqc 1 (by omega)) (h1 ▸ hd)
    rw [←h1,←h' i hi,ha,zero_add,mul_comm]
  left
  let t := (a:ZMod q)⁻¹*d
  refine ⟨t.val,ZMod.val_lt t,?_⟩
  have h0 := h' 0 (by omega)
  rw [Nat.cast_zero,zero_mul,add_zero] at h0
  intro i hi
  apply char_ratio (r:=x 0) (s:=x i) hl hlq (hqc 0 (by omega)) (h0 ▸ ha)
  rw [←h0,←h' i hi,Nat.cast_add,Nat.cast_mul,Nat.cast_one,ZMod.natCast_zmod_val]
  unfold t
  rw [mul_add,mul_one,mul_left_comm (a:ZMod q) (i:ZMod q),←mul_assoc (a:ZMod q),
    mul_inv_cancel₀ ha,one_mul]

#print axioms direction
end JSP546.High
