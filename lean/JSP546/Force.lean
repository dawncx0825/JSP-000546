import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace JSP546.Force

def obs (p z i : ℕ) := ((i*(1+i*z))%p)^((p-1)/2)%p

def test (p z : ℕ) : Bool :=
  let b := if obs p z 1 = 0 then obs p z 2 else obs p z 1
  (List.range 10).all (fun i => obs p z (i+1) == 0 || obs p z (i+1) == b)

def checks (p : ℕ) : Bool :=
  decide (p.Prime ∧ 2 ∣ p-1) && (List.range p).all fun z => !test p z

def packet : List ℕ :=
  [11,13,17,19,23,29,31,37,41,53,59,71,73,79,89,97,107,113,137,139,149,151,157,191,197]

def valid : List ℕ → Bool
  | [] => true
  | p::ps => checks p && decide (p.Coprime ps.prod) && valid ps

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
lemma checked : valid packet = true ∧ 2^146 ≤ packet.prod := by decide +kernel

def Profile (E : ℕ) (D : ℤ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ 10 → ∃ r : ℤ, (i:ℤ)*(E+i*D)=r^2

theorem force_dvd {E p : ℕ} {D : ℤ} (h : Profile E D) (hp : checks p = true) :
    p ∣ E := by
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    Bool.not_eq_true'] at hp
  obtain ⟨⟨hpr,h2⟩,hp⟩ := hp
  have : Fact p.Prime := ⟨hpr⟩
  by_contra hn
  have he : (E : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff E p).mp hn
  let u : ZMod p := (E:ZMod p)⁻¹
  let z := (u*D).val
  have hz : (z:ZMod p) = u*D := ZMod.natCast_zmod_val _
  have hu : u*E=1 := inv_mul_cancel₀ he
  let b := (u^((p-1)/2)).val
  have ho (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 10) :
      obs p z i = 0 ∨ obs p z i = b := by
    obtain ⟨r,hr⟩ := h i hi hi'
    have hr' : (i:ZMod p)*(E+i*(D:ZMod p)) = (r:ZMod p)^2 := by
      have e := congrArg (fun x : ℤ => (x:ZMod p)) hr
      push_cast at e
      exact e
    have hq : (i:ZMod p)*(1+i*(z:ZMod p)) = u*(r:ZMod p)^2 := by
      rw [hz,← hr',← hu]; ring
    have hh : obs p z i = (u^((p-1)/2)*(r:ZMod p)^(p-1)).val := by
      have ht : ((i:ZMod p)*(1+i*(z:ZMod p)))^((p-1)/2) =
          u^((p-1)/2)*(r:ZMod p)^(p-1) := by
        rw [hq,mul_pow,← pow_mul,Nat.mul_div_cancel' h2]
      rw [← ht,← Nat.cast_one (R:=ZMod p),← Nat.cast_mul,← Nat.cast_add,← Nat.cast_mul,
        ← Nat.cast_pow,ZMod.val_natCast]
      exact (Nat.pow_mod _ _ _).symm
    by_cases hx : (r:ZMod p) = 0
    · left
      rw [hh,hx,zero_pow (by have := hpr.one_lt; omega : p-1≠0),mul_zero,ZMod.val_zero]
    · right
      rw [hh,ZMod.pow_card_sub_one_eq_one hx,mul_one]
  have nz : obs p z 1 ≠ 0 ∨ obs p z 2 ≠ 0 := by
    have aux (i : ℕ) (ho' : obs p z i = 0) : (i:ZMod p)*(1+i*(z:ZMod p))=0 := by
      have h : ((i:ZMod p)*(1+i*(z:ZMod p)))^((p-1)/2) = 0 := by
        apply ZMod.val_injective
        rw [ZMod.val_zero]
        simpa only [obs, Nat.pow_mod, ← ZMod.val_natCast,Nat.cast_pow,Nat.cast_mul,
          Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val] using ho'
      exact eq_zero_of_pow_eq_zero h
    by_contra! h
    have h1 := aux _ h.1
    have h2' := aux _ h.2
    norm_num at h1 h2'
    have hne : (2:ZMod p) ≠ 0 := by
      have hlt : 2 < p := by have := hpr.one_lt; omega
      exact_mod_cast (mt (ZMod.natCast_eq_zero_iff 2 p).mp
        (fun h => (not_le.mpr hlt) (Nat.le_of_dvd (by decide) h)))
    have hh : (1:ZMod p)+2*z=0 := h2'.resolve_left hne
    have hn' : (1:ZMod p)=0 := by
      calc
        _ = 2*(1+(z:ZMod p))-(1+2*z) := by ring
        _ = 0 := by rw [h1,hh]; ring
    exact one_ne_zero hn'
  have hb : (if obs p z 1 = 0 then obs p z 2 else obs p z 1) = b := by
    split
    next h1 => exact (ho 2 (by decide) (by decide)).resolve_left (nz.resolve_left (not_not.mpr h1))
    next h1 => exact (ho 1 (by decide) (by decide)).resolve_left h1
  have pass : test p z = true := by
    simp only [test,hb,List.all_eq_true,Bool.or_eq_true,beq_iff_eq,List.mem_range]
    intro i hi
    exact ho (i+1) (by omega) (by omega)
  exact Bool.false_ne_true ((hp z (List.mem_range.mpr (ZMod.val_lt _))).symm.trans pass)

theorem height {E M : ℕ} {D : ℤ} (he : 0<E) (hem : E ≤ M) (h : Profile E D) :
    (100:ℝ) ≤ Real.log M := by
  have aux (ps : List ℕ) (hh : valid ps = true) : ps.prod ∣ E := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hh
      exact hh.1.2.mul_dvd_of_dvd_of_dvd (force_dvd h hh.1.1) (ih hh.2)
  have hm := checked.2.trans ((Nat.le_of_dvd he (aux packet checked.1)).trans hem)
  have hh := Real.log_le_log (by norm_num : (0:ℝ)<2^146)
    (show (2:ℝ)^146 ≤ M by exact_mod_cast hm)
  rw [Real.log_pow] at hh
  norm_num at hh
  linarith [Real.log_two_gt_d9]

#print axioms height
end JSP546.Force
