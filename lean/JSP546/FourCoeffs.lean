import JSP546.Mass

namespace JSP546
open Nat Finset

def Coeff (l c0 c1 c2 c3 : ℕ) : Prop :=
  ∃ b0 b1 b2 b3 t0 t3 : ℕ, c0=b0*t0 ∧ c1=b1 ∧ c2=b2 ∧ c3=b3*t3 ∧
    ((b0=1 ∧ b1=1 ∧ b2=1 ∧ b3=1) ∨
     (b0=2 ∧ b1=1 ∧ b2=2^(l-1) ∧ b3=1) ∨
     (b0=2^(l-1) ∧ b1=1 ∧ b2=2 ∧ b3=1) ∨
     (b0=1 ∧ b1=2 ∧ b2=1 ∧ b3=2^(l-1)) ∨
     (b0=1 ∧ b1=2^(l-1) ∧ b2=1 ∧ b3=2)) ∧
    ((t0=1 ∧ t3=1) ∨ (t0=3 ∧ t3=3^(l-1)) ∨ (t0=3^(l-1) ∧ t3=3))

private theorem extract23 {X l : ℕ} (hX : 0 < X) (_hl : 2 ≤ l)
    (h : ∀ p ∈ X.primeFactors, 3 < p → X.factorization p % l = 0) :
    ∃ x, X = 2^(X.factorization 2 % l)*3^(X.factorization 3 % l)*x^l := by
  let S := ({2,3} : Finset ℕ) ∪ X.primeFactors
  let f := fun p : ℕ => X.factorization p
  have hprod : X = ∏ p ∈ S, p^(f p) := by
    refine (Nat.prod_factorization_pow_eq_self hX.ne').symm.trans ?_
    refine Finset.prod_subset subset_union_right ?_
    intro p _ hm
    have hz : X.factorization p = 0 := by
      rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
    simp [hz]
  have hres : 2^(f 2 % l)*3^(f 3 % l) = ∏ p ∈ S, p^(f p % l) := by
    have h2 : (∏ p ∈ ({2,3} : Finset ℕ), p^(f p % l)) = 2^(f 2 % l)*3^(f 3 % l) := by simp
    refine h2.symm.trans (Finset.prod_subset subset_union_left ?_)
    intro p hp hm
    have hp' := (mem_union.mp hp).resolve_left hm
    have h2 := (mem_primeFactors.mp hp').1.two_le
    simp only [mem_insert, mem_singleton] at hm
    rw [show f p % l = 0 from h p hp' (by omega), pow_zero]
  refine ⟨∏ p ∈ S, p^(f p/l), hprod.trans ?_⟩
  rw [hres, ← Finset.prod_pow, ← prod_mul_distrib]
  refine prod_congr rfl (fun p _ => ?_)
  rw [← pow_mul, ← pow_add, mul_comm (f p/l), Nat.mod_add_div]

private theorem large_residue {a d y l i p : ℕ} (ha : 0 < a) (hc : a.Coprime d)
    (eq : block a d 3 = y^l) (hi : i ≤ 3) (hp : p ∈ (a+i*d).primeFactors)
    (hp3 : 3 < p) : (a+i*d).factorization p % l = 0 := by
  obtain ⟨pp,dv,_⟩ := mem_primeFactors.mp hp
  have div : a+i*d ∣ block a d 3 :=
    dvd_prod_of_mem (fun i => a+i*d) (mem_range.mpr (by omega))
  have hv := (Nat.factorization_le_iff_dvd (by omega) (block_pos ha d 3).ne').mpr div p
  have hu := product_factorization_le (n:=3) ha hc pp
  change (block a d 3).factorization p ≤ _ at hu
  rw [Nat.factorization_eq_zero_of_not_dvd (mt pp.dvd_factorial.mp (not_le.mpr hp3)), add_zero] at hu
  obtain ⟨j,hj,he⟩ := peak_witness a d 3 p
  have ht := pp.factorization_pos_of_dvd (by omega : a+i*d ≠ 0) dv
  have dj : p ∣ a+j*d := by
    rw [← pow_one p]
    exact (pp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
  have hji : j=i := by
    have h1 := common_dvd_gap hc dj dv
    have h2 := common_dvd_gap hc dv dj
    by_cases h : j=i
    · exact h
    rcases lt_or_gt_of_ne h with h'|h'
    · have := Nat.le_of_dvd (by omega) h2
      omega
    · have := Nat.le_of_dvd (by omega) h1
      omega
  subst j
  rw [show (a+i*d).factorization p = (block a d 3).factorization p by omega, eq,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.mul_mod_right]

private theorem sum_val {a d y l : ℕ} (ha : 0 < a) (eq : block a d 3 = y^l) (p : ℕ) :
    l ∣ a.factorization p + (a+d).factorization p +
      (a+2*d).factorization p + (a+3*d).factorization p := by
  have h := congrArg (fun m : ℕ => m.factorization p) eq
  unfold block at h
  rw [Nat.factorization_prod_apply (fun _ _ => by omega), factorization_pow,
    Finsupp.smul_apply, smul_eq_mul] at h
  simp only [sum_range_succ, sum_range_zero, zero_mul, add_zero, zero_add, one_mul] at h
  exact ⟨_, h⟩

private theorem pair_residue {l u v : ℕ} (hl : 2 ≤ l) (h : l ∣ u+v)
    (hm : u=1 ∨ v=1) :
    (u%l=1 ∧ v%l=l-1) ∨ (u%l=l-1 ∧ v%l=1) := by
  have aux {w : ℕ} (hw : l ∣ w+1) : w%l = l-1 := by
    have h1 := Nat.mod_eq_zero_of_dvd hw
    rw [← Nat.mod_add_mod] at h1
    have h2 := Nat.mod_lt w (by omega : 0 < l)
    by_contra hg
    rw [Nat.mod_eq_of_lt (by omega : w%l+1 < l)] at h1
    omega
  rcases hm with rfl|rfl
  · exact Or.inl ⟨Nat.mod_eq_of_lt (by omega),aux (by rw [add_comm]; exact h)⟩
  · exact Or.inr ⟨aux h,Nat.mod_eq_of_lt (by omega)⟩

private theorem one_of_pair {a d i p : ℕ} (ha : 0 < a) (hc : a.Coprime d)
    (hp : p.Prime) (hi : p ∣ a+i*d) (hj : p ∣ a+(i+p)*d) :
    (a+i*d).factorization p = 1 ∨ (a+(i+p)*d).factorization p = 1 := by
  by_contra! h
  have u := hp.factorization_pos_of_dvd (by omega) hi
  have v := hp.factorization_pos_of_dvd (by omega) hj
  have h1 : p^2 ∣ a+i*d := (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
  have h2 : p^2 ∣ a+(i+p)*d := (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
  have h3 := common_dvd_gap hc h2 h1
  rw [Nat.add_sub_cancel_left] at h3
  have h4 := Nat.le_of_dvd hp.pos h3
  nlinarith [hp.two_le]


private theorem two_pattern {a d y l : ℕ} (ha : 0 < a) (hc : a.Coprime d)
    (hl : 2 ≤ l) (eq : block a d 3 = y^l) :
    let b := fun X : ℕ => 2^(X.factorization 2 % l)
    (b a=1 ∧ b (a+d)=1 ∧ b (a+2*d)=1 ∧ b (a+3*d)=1) ∨
    (b a=2 ∧ b (a+d)=1 ∧ b (a+2*d)=2^(l-1) ∧ b (a+3*d)=1) ∨
    (b a=2^(l-1) ∧ b (a+d)=1 ∧ b (a+2*d)=2 ∧ b (a+3*d)=1) ∨
    (b a=1 ∧ b (a+d)=2 ∧ b (a+2*d)=1 ∧ b (a+3*d)=2^(l-1)) ∨
    (b a=1 ∧ b (a+d)=2^(l-1) ∧ b (a+2*d)=1 ∧ b (a+3*d)=2) := by
  dsimp only
  have h := sum_val ha eq 2
  by_cases he : 2 ∣ a
  · have hnd : ¬ 2 ∣ d := by
      intro hd
      have hz := Nat.dvd_gcd he hd
      rw [hc.gcd_eq_one] at hz
      omega
    have h1 := Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ a+d)
    have h3 := Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ a+3*d)
    have hm := one_of_pair (i:=0) ha hc Nat.prime_two (by omega) (by omega)
    simp only [zero_mul, add_zero, zero_add] at hm
    rw [h1,h3,add_zero,add_zero] at h
    rcases pair_residue hl h hm with ⟨hu,hv⟩|⟨hu,hv⟩
    · exact Or.inr (Or.inl (by simp [hu,hv,h1,h3]))
    · exact Or.inr (Or.inr (Or.inl (by simp [hu,hv,h1,h3])))
  have h0 := Nat.factorization_eq_zero_of_not_dvd he
  have h2 := Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ a+2*d)
  by_cases ho : 2 ∣ a+d
  · have hm := one_of_pair (i:=1) ha hc Nat.prime_two (by omega) (by omega)
    simp only [one_mul, show 1+2 = 3 by rfl] at hm
    rw [h0,h2,zero_add,add_zero] at h
    rcases pair_residue hl h hm with ⟨hu,hv⟩|⟨hu,hv⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp [hu,hv,h0,h2]))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by simp [hu,hv,h0,h2]))))
  have h1 := Nat.factorization_eq_zero_of_not_dvd ho
  have h3 := Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ a+3*d)
  exact Or.inl (by simp [h0,h1,h2,h3])

private theorem three_pattern {a d y l : ℕ} (ha : 0 < a) (hc : a.Coprime d)
    (hl : 2 ≤ l) (eq : block a d 3 = y^l) :
    let t := fun X : ℕ => 3^(X.factorization 3 % l)
    t (a+d)=1 ∧ t (a+2*d)=1 ∧ ((t a=1 ∧ t (a+3*d)=1) ∨
      (t a=3 ∧ t (a+3*d)=3^(l-1)) ∨ (t a=3^(l-1) ∧ t (a+3*d)=3)) := by
  dsimp only
  have h := sum_val ha eq 3
  by_cases he : 3 ∣ a
  · have hnd : ¬ 3 ∣ d := by
      intro hd
      have hz := Nat.dvd_gcd he hd
      rw [hc.gcd_eq_one] at hz
      omega
    have h1 := Nat.factorization_eq_zero_of_not_dvd (by omega : ¬3 ∣ a+d)
    have h2 := Nat.factorization_eq_zero_of_not_dvd (by omega : ¬3 ∣ a+2*d)
    have hm := one_of_pair (i:=0) ha hc Nat.prime_three (by omega) (by omega)
    simp only [zero_mul, add_zero, zero_add] at hm
    rw [h1,h2,add_zero,add_zero] at h
    refine ⟨by simp [h1],by simp [h2], Or.inr ?_⟩
    rcases pair_residue hl h hm with ⟨hu,hv⟩|⟨hu,hv⟩
    · exact Or.inl (by simp [hu,hv])
    · exact Or.inr (by simp [hu,hv])
  have h0 := Nat.factorization_eq_zero_of_not_dvd he
  have h3 := Nat.factorization_eq_zero_of_not_dvd (by omega : ¬3 ∣ a+3*d)
  rw [h0,h3,zero_add,add_zero] at h
  by_cases ho : 3 ∣ a+d
  · have h2 := Nat.factorization_eq_zero_of_not_dvd (by omega : ¬3 ∣ a+2*d)
    rw [h2,add_zero] at h
    simp [h0,h2,h3,Nat.mod_eq_zero_of_dvd h]
  have h1 := Nat.factorization_eq_zero_of_not_dvd ho
  rw [h1,zero_add] at h
  simp [h0,h1,h3,Nat.mod_eq_zero_of_dvd h]

theorem four_power_coeffs₂ {a d y l : ℕ} (ha : 0 < a) (_hd : 0 < d)
    (hc : a.Coprime d) (hl : 2 ≤ l) (eq : block a d 3 = y^l) :
    ∃ c0 c1 c2 c3 x0 x1 x2 x3 : ℕ, a = c0*x0^l ∧ a+d = c1*x1^l ∧
      a+2*d = c2*x2^l ∧ a+3*d = c3*x3^l ∧ Coeff l c0 c1 c2 c3 := by
  have h (i : ℕ) (hi : i ≤ 3) :=
    extract23 (show 0 < a+i*d by omega) hl (fun _ hp => large_residue ha hc eq hi hp)
  obtain ⟨x0,h0⟩ := h 0 (by decide)
  obtain ⟨x1,h1⟩ := h 1 (by decide)
  obtain ⟨x2,h2⟩ := h 2 (by decide)
  obtain ⟨x3,h3⟩ := h 3 (by decide)
  simp only [zero_mul, add_zero] at h0
  simp only [one_mul] at h1
  obtain ⟨ht1,ht2,ht⟩ := three_pattern ha hc hl eq
  dsimp only at ht1 ht2 ht
  rw [ht1,mul_one] at h1
  rw [ht2,mul_one] at h2
  let b := fun X : ℕ => 2^(X.factorization 2 % l)
  let t := fun X : ℕ => 3^(X.factorization 3 % l)
  exact ⟨b a*t a,b (a+d),b (a+2*d),b (a+3*d)*t (a+3*d),x0,x1,x2,x3,h0,h1,h2,h3,
    b a,b (a+d),b (a+2*d),b (a+3*d),t a,t (a+3*d),rfl,rfl,rfl,rfl,two_pattern ha hc hl eq,ht⟩

theorem four_power_coeffs {a d y l : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hc : a.Coprime d) (hl : 5 ≤ l) (eq : block a d 3 = y^l) :
    ∃ c0 c1 c2 c3 x0 x1 x2 x3 : ℕ, a = c0*x0^l ∧ a+d = c1*x1^l ∧
      a+2*d = c2*x2^l ∧ a+3*d = c3*x3^l ∧ Coeff l c0 c1 c2 c3 := by
  exact four_power_coeffs₂ ha hd hc (by omega) eq

theorem four_middle_power {a d y l : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hc : a.Coprime d) (hl : 2 ≤ l) (eq : block a d 3 = y^l) :
    ∃ x : ℕ, a+d = x^l ∨ a+2*d = x^l := by
  obtain ⟨c0,c1,c2,c3,x0,x1,x2,x3,_,h1,h2,_,b0,b1,b2,b3,t0,t3,_,hc1,hc2,_,hb,_⟩ :=
    four_power_coeffs₂ ha hd hc hl eq
  rw [hc1] at h1
  rw [hc2] at h2
  have h : b1 = 1 ∨ b2 = 1 := by
    rcases hb with h|h|h|h|h
    · exact Or.inl h.2.1
    · exact Or.inl h.2.1
    · exact Or.inl h.2.1
    · exact Or.inr h.2.2.1
    · exact Or.inr h.2.2.1
  rcases h with rfl|rfl
  · exact ⟨x1, Or.inl (by simpa using h1)⟩
  · exact ⟨x2, Or.inr (by simpa using h2)⟩

#print axioms four_power_coeffs₂
#print axioms four_power_coeffs
#print axioms four_middle_power
end JSP546
