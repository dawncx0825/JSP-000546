import JSP546.SexticDiscr

/-! Inertness of two follows from the order of the image of beta. -/
namespace JSP546.Sextic
open NumberField Module Ideal
noncomputable section
set_option maxHeartbeats 800000

theorem norm_2 : Ideal.absNorm (Ideal.span {(2:𝓞 K)}) = 64 := by
  simpa [RingOfIntegers.rank, degreeK] using (Ideal.absNorm_span_natCast (S:=𝓞 K) 2)

theorem ideal_eq_of_norm {I J : Ideal (𝓞 K)} (h : I≤J) (hn : absNorm I = absNorm J)
    (hne : absNorm J ≠ 0) : I=J := by
  obtain ⟨A,rfl⟩ := Ideal.dvd_iff_le.mpr h
  rw [map_mul] at hn
  have hu : absNorm A = 1 :=
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne) (by rw [hn,mul_one])
  rw [Ideal.absNorm_eq_one_iff.mp hu,← Ideal.one_eq_top,mul_one]

private lemma nine_gcd : ∀ q : Fin 65, q.val ∣ 64 → q.val ≠ 1 → q.val ≠ 64 →
    Nat.gcd 9 (q.val-1) ∣ 3 := by decide +kernel

private lemma max_norm {J : Ideal (𝓞 K)} (hm : J.IsMaximal) (h : Ideal.span {(2:𝓞 K)} ≤ J) :
    absNorm J = 64 := by
  have hd := Ideal.absNorm_dvd_absNorm_of_le h
  rw [norm_2] at hd
  have h0 : absNorm J ≠ 0 := by intro e; rw [e] at hd; revert hd; decide
  have h1 : absNorm J ≠ 1 := fun e => hm.ne_top (Ideal.absNorm_eq_one_iff.mp e)
  let : Finite (𝓞 K ⧸ J) := (Ideal.absNorm_ne_zero_iff J).mp h0
  let := Fintype.ofFinite (𝓞 K ⧸ J)
  let := Ideal.Quotient.field J
  let x := Ideal.Quotient.mk J beta
  have h2 : (2:𝓞 K ⧸ J) = 0 := by
    simpa only [map_ofNat] using (Ideal.Quotient.eq_zero_iff_mem.mpr ((Ideal.span_singleton_le_iff_mem J).mp h))
  have e : x^6-3*x^3+3=0 := by
    simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero] using
      congrArg (Ideal.Quotient.mk J) Pbeta
  have hx9 : x^9 = 1 := by
    linear_combination (x^3-1)*e + (2*x^6-3*x^3+1)*h2
  have hx3 : x^3 ≠ 1 := by
    intro hx
    have : (1:𝓞 K ⧸ J) = 0 := by linear_combination e - (x^3-2)*hx
    exact one_ne_zero this
  have hxn : x ≠ 0 := by intro he; simp [he] at hx9
  have hxq := FiniteField.pow_card_sub_one_eq_one x hxn
  have hcard : absNorm J = Fintype.card (𝓞 K ⧸ J) := Nat.card_eq_fintype_card (α:=𝓞 K ⧸ J)
  rw [← hcard] at hxq
  by_contra hn
  have hg := nine_gcd ⟨absNorm J, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd h1 hn
  exact hx3 (orderOf_dvd_iff_pow_eq_one.mp
    ((Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hx9) (orderOf_dvd_of_pow_eq_one hxq)).trans hg))

theorem max_two : (Ideal.span {(2:𝓞 K)}).IsMaximal := by
  have ht : Ideal.span {(2:𝓞 K)} ≠ ⊤ := by
    intro h
    have hn := norm_2
    rw [h,absNorm_top] at hn
    contradiction
  obtain ⟨J,hm,h⟩ := Ideal.exists_le_maximal _ ht
  have hn := max_norm hm h
  rw [ideal_eq_of_norm h (norm_2.trans hn.symm) (by omega)]
  exact hm

theorem prime_two : Prime (2:𝓞 K) :=
  (Ideal.span_singleton_prime (by norm_num)).mp max_two.isPrime

theorem finite_field_63 : ∀ x : 𝓞 K, ¬ 2 ∣ x → 2 ∣ x^63-1 := by
  intro x hx
  let J := Ideal.span {(2:𝓞 K)}
  let : J.IsMaximal := max_two
  let : Finite (𝓞 K ⧸ J) := (Ideal.absNorm_ne_zero_iff J).mp (by rw [show absNorm J=64 from norm_2]; decide)
  let := Fintype.ofFinite (𝓞 K ⧸ J)
  let := Ideal.Quotient.field J
  have hne : Ideal.Quotient.mk J x ≠ 0 :=
    fun h => hx (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have e := FiniteField.pow_card_sub_one_eq_one _ hne
  have hcard : absNorm J = Fintype.card (𝓞 K ⧸ J) := Nat.card_eq_fintype_card (α:=𝓞 K ⧸ J)
  rw [← hcard,show absNorm J=64 from norm_2] at e
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I:=J)).mp
  rw [map_sub,map_pow,map_one,sub_eq_zero]
  exact e

#print axioms prime_two
#print axioms finite_field_63
end
end JSP546.Sextic
