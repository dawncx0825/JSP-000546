import JSP546.CenterRows

/-! A block of eleven consecutive square relations forces a large intercept. -/
namespace JSP546
namespace Center
open Force (obs)

private theorem obs_eq (p z i : ℕ) [Fact p.Prime] :
    obs p z i = (((i:ZMod p)*(1+i*(z:ZMod p)))^((p-1)/2)).val := by
  rw [← Nat.cast_one (R:=ZMod p),← Nat.cast_mul,← Nat.cast_add,← Nat.cast_mul,
    ← Nat.cast_pow,ZMod.val_natCast]
  exact (Nat.pow_mod _ _ _).symm

theorem force_dvd {b h X p : ℕ} {D : ℤ}
    (hr : ∀ i : ℕ, i≤10 → ∃ r : ℤ, ((b:ℤ)+i*h)*(X+i*D)=r^2)
    (hp : checks b h p = true) :
    p ∣ ((h:ℤ)*X-b*D).natAbs := by
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    Bool.not_eq_true'] at hp
  obtain ⟨⟨hpr,h2⟩,hp⟩ := hp
  have : Fact p.Prime := ⟨hpr⟩
  by_contra hn
  have he : (h:ZMod p)*X-b*(D:ZMod p) ≠ 0 := by
    intro e
    apply hn
    apply Int.natCast_dvd_natCast.mp
    apply Int.dvd_natAbs.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    exact e
  let u : ZMod p := ((h:ZMod p)*X-b*(D:ZMod p))⁻¹
  let z := (u*D).val
  have hz : (z:ZMod p) = u*D := ZMod.natCast_zmod_val _
  have hu : u*((h:ZMod p)*X-b*(D:ZMod p))=1 := inv_mul_cancel₀ he
  let w := ((u*h)^((p-1)/2)).val
  have ho (i : ℕ) (hi : i≤10) :
      obs p z (b+i*h) = 0 ∨ obs p z (b+i*h) = w := by
    obtain ⟨r,hr⟩ := hr i hi
    have hr' : ((b:ZMod p)+i*h)*(X+i*(D:ZMod p)) = (r:ZMod p)^2 := by
      have e := congrArg (fun x : ℤ => (x:ZMod p)) hr
      push_cast at e
      exact e
    have hq : ((b:ZMod p)+i*h)*(1+((b:ZMod p)+i*h)*(z:ZMod p)) =
        (u*h)*(r:ZMod p)^2 := by
      rw [hz,← hr',← hu]
      ring
    have hh : obs p z (b+i*h) =
        ((u*h)^((p-1)/2)*(r:ZMod p)^(p-1)).val := by
      rw [obs_eq,Nat.cast_add,Nat.cast_mul,hq,mul_pow,← pow_mul,Nat.mul_div_cancel' h2]
    by_cases hx : (r:ZMod p) = 0
    · left
      rw [hh,hx,zero_pow (by have := hpr.one_lt; omega : p-1≠0),mul_zero,ZMod.val_zero]
    · right
      rw [hh,ZMod.pow_card_sub_one_eq_one hx,mul_one]
  have hw : pick b h p z = 0 ∨ pick b h p z = w := by
    unfold pick
    split
    · simpa only [one_mul] using ho 1 (by decide)
    · simpa only [zero_mul,add_zero] using ho 0 (by decide)
  have pass : test b h p z = true := by
    simp only [test,Bool.or_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range]
    exact hw.imp_right (fun h => fun i hi => (ho i (by omega)).imp_right (·.trans h.symm))
  exact Bool.false_ne_true ((hp z (List.mem_range.mpr (ZMod.val_lt _))).symm.trans pass)

end Center

theorem center_height {b h X : ℕ} {D : ℤ}
    (hb : (1≤b ∧ b≤12 ∧ h=1) ∨ (b=1 ∧ h=2))
    (hE : (h:ℤ)*X-b*D ≠ 0)
    (hr : ∀ i : ℕ, i≤10 → ∃ r : ℤ, ((b:ℤ)+i*h)*(X+i*D)=r^2) :
    (104:ℝ) ≤ Real.log (((h:ℤ)*X-b*D).natAbs) := by
  have aux (ps : List ℕ) (hh : Center.valid b h ps = true) : ps.prod ∣ ((h:ℤ)*X-b*D).natAbs := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [Center.valid,Bool.and_eq_true,decide_eq_true_eq] at hh
      exact hh.1.2.mul_dvd_of_dvd_of_dvd (Center.force_dvd hr hh.1.1) (ih hh.2)
  obtain ⟨P,hP,hP'⟩ := Center.rows hb
  have hm := hP'.trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hE) (aux P hP))
  have hh := Real.log_le_log (by norm_num : (0:ℝ)<2^151)
    (show (2:ℝ)^151 ≤ ((h:ℤ)*X-b*D).natAbs by exact_mod_cast hm)
  rw [Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  linarith [Real.log_two_gt_d9]

#print axioms center_height
end JSP546
