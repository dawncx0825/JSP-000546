import JSP546.SexticUnits

/-! The unit classification forces the leading congruence, and in the second
case gives the square root up to rational scaling. -/
namespace JSP546.Sextic
open NumberField Polynomial
noncomputable section

private theorem compare_sq (hp : Prime (2:𝓞 K)) {A k T h y : 𝓞 K}
    (e : beta^2+2*A=(1+2*k)*(1+2*T+4*h)*y^2) :
    2 ∣ A-(k+T)*beta^2 := by
  let M := h+k*(T+2*h)
  have e' : beta^2+2*A=(1+2*(k+T)+4*M)*y^2 := by
    dsimp [M]
    linear_combination e
  have hy : 2 ∣ y-beta := by
    apply hp.dvd_of_dvd_pow (n:=2)
    refine ⟨A-(k+T+2*M)*y^2-beta*y+beta^2,?_⟩
    linear_combination -e'
  obtain ⟨v,hv⟩ := hy
  rw [sub_eq_iff_eq_add.mp hv] at e'
  refine ⟨M*beta^2+(v^2+v*beta)*(1+2*(k+T)+4*M),?_⟩
  apply mul_left_cancel₀ hp.ne_zero
  linear_combination e'

private theorem extract_bits (hp : Prime (2:𝓞 K)) (i : Bits) (x y z k : ℤ)
    (h : (2:𝓞 K) ∣ x*beta^4+y*beta^2+z-(k+tag i)*beta^2) :
    2 ∣ x ∧ (4 ∣ 2*z → i.2.1=0 ∧ i.2.2=0) := by
  have hne : ¬ (2:𝓞 K) ∣ beta := by
    intro he
    obtain ⟨a,ha⟩ := he
    have h1 : (2:𝓞 K) ∣ 1 := by
      refine ⟨-1-32*a^6+12*a^3,?_⟩
      have hb := Pbeta
      rw [ha] at hb
      linear_combination hb
    exact hp.not_isUnit (isUnit_iff_dvd_one.mpr h1)
  have h' := four_independent hp (y-k-i.1.val) (z-i.2.1.val) x (z-i.2.2.val) (by
    apply (hp.dvd_or_dvd (a:=beta^2) _).resolve_left
      (fun h' => hne (hp.dvd_of_dvd_pow h'))
    obtain ⟨r,hr⟩ := h
    refine ⟨r+2*z*(beta^3-1),?_⟩
    push_cast
    unfold tag at hr
    linear_combination hr+(z:𝓞 K)*Pbeta)
  refine ⟨h'.2.2.1,fun hz => ?_⟩
  constructor <;> apply Fin.ext <;> omega

private theorem parity (hp : Prime (2:𝓞 K)) {u b w c : ℤ} (had : Admissible u b w)
    (hc : ¬2∣c) {i : Bits} {s : 𝓞 K}
    (he : aeval alpha (U u b w) = (c:𝓞 K)*(E i).val*s^2) :
    4 ∣ u ∧ (4∣w → i.2.1=0 ∧ i.2.2=0) := by
  obtain ⟨⟨x,hx⟩,hb,⟨z,hz⟩,_⟩ := had
  obtain ⟨y,hy⟩ : ∃ y, b=1+2*y := ⟨b/2,by omega⟩
  obtain ⟨k,hk⟩ : ∃ k, c=1+2*k := ⟨c/2,by omega⟩
  obtain ⟨h,hh⟩ := E_tag i
  rw [hx,hy,hz,hk,hh] at he
  simp only [U,map_add,map_mul,map_pow,aeval_C,aeval_X,algebraMap_int_eq,
    Int.coe_castRingHom,alpha] at he
  push_cast at he
  have h' := extract_bits hp i x y z k (compare_sq hp (h:=h) (y:=s) (by linear_combination he))
  rw [hz]
  exact ⟨by omega,h'.2⟩

theorem split_of_units (hp : Prime (2:𝓞 K)) (hr : NumberField.Units.rank K=2)
    (hs : UnitSquare) : Lower ∧ Split := by
  have aux (u b w : ℤ) (h : Admissible u b w) :
      ∃ (c : ℤ) (i : Bits) (s : 𝓞 K), ¬2 ∣ c ∧
      aeval alpha (U u b w) = (c:𝓞 K)*(E i).val*s^2 := by
    obtain ⟨r,c,ε,hc,he⟩ := hs u b w h
    obtain ⟨i,y,hy⟩ := all_units hp hr ε
    refine ⟨c,i,y.val*r,hc,?_⟩
    rw [he,hy,Units.val_mul,Units.val_pow_eq_pow_val]
    ring
  constructor
  · intro u b w h
    obtain ⟨c,i,s,hc,he⟩ := aux u b w h
    exact (parity hp h hc he).1
  intro u b w h hw
  obtain ⟨c,i,s,hc,he⟩ := aux u b w h
  obtain ⟨hi,hj⟩ := (parity hp h hc he).2 hw
  have ht : (E i).val = ((-1:ℤ)^i.1.val : ℤ) := by
    simp [E,hi,hj]
  let m : ℤ := c*(-1)^i.1.val
  have hm : m≠0 := mul_ne_zero (by omega) (pow_ne_zero _ (by decide))
  have hq : (m:ℚ)≠0 := by exact_mod_cast hm
  have eq : aeval α (U u b w) = algebraMap ℚ K (m:ℚ) * (s:K)^2 := by
    rw [← alpha_coe,RingOfIntegers.coe_eq_algebraMap,aeval_algebraMap_apply,he,ht]
    simp [m]
  refine ⟨s,(m:ℚ)⁻¹,inv_ne_zero hq,?_⟩
  rw [eq,←mul_assoc,←map_mul,inv_mul_cancel₀ hq,map_one,one_mul]

#print axioms split_of_units
end
end JSP546.Sextic
