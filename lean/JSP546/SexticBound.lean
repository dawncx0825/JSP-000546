import JSP546.SexticTwo

/-! Reduction of the class number calculation to five residue characteristics. -/
namespace JSP546.Sextic
open NumberField Module NumberField.InfinitePlace Ideal Real
noncomputable section
set_option maxHeartbeats 1400000

private theorem minkowski_lt :
    (4 / Real.pi) ^ nrComplexPlaces K *
      ((finrank ℚ K).factorial / (finrank ℚ K : ℝ) ^ finrank ℚ K * √|(discr K:ℝ)|) < 14 := by
  rw [degreeK,complexK]
  have h : (discr K:ℝ)^2 ≤ (3:ℝ)^22 := by
    exact_mod_cast Int.le_of_dvd (by norm_num : (0:ℤ)<3^22) discr_divides
  have habs : |(discr K:ℝ)| ≤ 421^2 := by
    have ha := sq_abs (discr K:ℝ)
    nlinarith
  have hs : √|(discr K:ℝ)| ≤ 421 := Real.sqrt_le_iff.mpr ⟨by norm_num,habs⟩
  calc
    _ ≤ (4 / (3.14:ℝ))^3 * ((6:ℕ).factorial / (6:ℝ)^6 * 421) := by
      simp only [Nat.cast_ofNat]
      gcongr
      exact Real.pi_gt_d2.le
    _ < 14 := by norm_num [Nat.factorial]

theorem principal_by_norm {J : Ideal (𝓞 K)} (hm : J.IsMaximal)
    {x : 𝓞 K} (hx : x ∈ J) (hp : (Algebra.norm ℤ x).natAbs.Prime) :
    Submodule.IsPrincipal J := by
  let I : Ideal (𝓞 K) := Ideal.span {x}
  have hi : (absNorm I).Prime := by rw [show I = Ideal.span {x} from rfl,absNorm_span_singleton]; exact hp
  have hp' := Ideal.isPrime_of_irreducible_absNorm (Nat.prime_iff.mp hi).irreducible
  have hne : I ≠ ⊥ := by intro h; rw [h,absNorm_bot] at hi; exact Nat.not_prime_zero hi
  have he := (hp'.isMaximal hne).eq_of_le hm.ne_top ((Ideal.span_singleton_le_iff_mem J).mpr hx)
  rw [←he]
  exact ⟨x,rfl⟩

theorem principal_beta {J : Ideal (𝓞 K)} (hm : J.IsMaximal) (hb : beta ∈ J) :
    Submodule.IsPrincipal J := by
  apply principal_by_norm hm hb
  have hn : Algebra.norm ℤ beta = 3 := by
    apply Int.cast_injective (α:=ℚ)
    rw [Algebra.coe_norm_int,beta_coe,βnorm]
    norm_num
  rw [hn]
  decide

private theorem three_case {J : Ideal (𝓞 K)} (hm : J.IsMaximal) (h : (3:𝓞 K) ∈ J) :
    Submodule.IsPrincipal J := by
  apply principal_beta hm
  have hb : beta^6 ∈ J := by
    rw [show beta^6 = 3*beta^3-3 by linear_combination Pbeta]
    exact J.sub_mem (J.mul_mem_right _ h) h
  exact hm.isPrime.mem_of_pow_mem 6 hb

private lemma primes_check : ∀ p : Fin 14, p.val.Prime →
    p.val=2 ∨ p.val=3 ∨ p.val=5 ∨ p.val=7 ∨ p.val=11 ∨ p.val=13 := by decide +kernel

theorem pid_of_small (h :
    ∀ (J : Ideal (𝓞 K)), J.IsMaximal → beta ∉ J →
    (absNorm J=5 ∨ absNorm J=7 ∨ absNorm J=11 ∨ absNorm J=13) →
    Submodule.IsPrincipal J) : IsPrincipalIdealRing (𝓞 K) := by
  apply RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  rintro ⟨J,hJ⟩ hpr hbound
  change Submodule.IsPrincipal J
  have hm : J.IsMaximal := hpr.isMaximal (nonZeroDivisors.coe_ne_zero ⟨J,hJ⟩)
  have hu : absNorm J < 14 := by exact_mod_cast hbound.trans_lt minkowski_lt
  obtain ⟨p,m,hm0,hp,hpp,he⟩ := Ideal.exists_prime_and_absNorm_eq_pow J
  have hp1 := Nat.pow_le_pow_right hpp.pos hm0
  rw [pow_one] at hp1
  rw [he] at hu
  by_cases h2 : p=2
  · subst p
    norm_num at hp
    rw [←max_two.eq_of_le hm.ne_top ((Ideal.span_singleton_le_iff_mem J).mpr hp)]
    exact ⟨2,rfl⟩
  by_cases h3 : p=3
  · subst p
    norm_num at hp
    exact three_case hm hp
  by_cases hb : beta ∈ J
  · exact principal_beta hm hb
  apply h J hm hb
  have hh : p=5 ∨ p=7 ∨ p=11 ∨ p=13 :=
    ((primes_check ⟨p,by omega⟩ hpp).resolve_left h2).resolve_left h3
  have hm1 : m=1 := by
    by_contra hm1
    have h5 : 5≤p := by omega
    have hw := (Nat.pow_le_pow_left h5 2).trans (Nat.pow_le_pow_right hpp.pos (show 2≤m by omega))
    omega
  rw [he,hm1,pow_one]
  exact hh

#print axioms pid_of_small
end
end JSP546.Sextic
