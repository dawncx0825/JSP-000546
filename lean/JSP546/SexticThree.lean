import JSP546.SexticField
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.PrincipalIdealDomain

/-! Factor extraction at the ramified prime and outside it. -/
namespace JSP546.Sextic
open Polynomial NumberField
noncomputable section

private theorem alpha_cubed : alpha^3 = 3*(beta^3-1) := by
  unfold alpha
  linear_combination Pbeta

private theorem cube_dvd_three : alpha^3 ∣ (3:𝓞 K) := by
  refine ⟨2-beta^3,?_⟩
  rw [alpha_cubed]
  linear_combination 3*Pbeta

private theorem alpha_dvd_three : alpha ∣ (3:𝓞 K) :=
  (dvd_pow_self _ (by decide : (3:ℕ) ≠ 0)).trans cube_dvd_three

private theorem remove_three {x : ℤ} (h : 3 ∣ x) : alpha^3 ∣ (x : 𝓞 K) := by
  apply cube_dvd_three.trans
  obtain ⟨y,hy⟩ := h
  exact ⟨y,by rw [hy]; push_cast; rfl⟩

private theorem odd_part {z : ℤ} {c : 𝓞 K} (hz : ¬3 ∣ z) {p : 𝓞 K} (hp : Prime p)
    (h3 : p ∣ 3) : ¬p ∣ (z:𝓞 K)+alpha*c := by
  have hc : IsCoprime (3:ℤ) z := Int.prime_three.coprime_iff_not_dvd.mpr hz
  have hc' : IsCoprime (3:𝓞 K) (z:𝓞 K) := by simpa using hc.map (Int.castRingHom (𝓞 K))
  have ha := hp.dvd_of_dvd_pow (show p ∣ alpha^3 by rw [alpha_cubed]; exact h3.mul_right _)
  intro h
  apply hp.not_isUnit
  apply hc'.isUnit_of_dvd' h3
  simpa using dvd_sub h (ha.mul_right c)

private theorem ramified {u b w : ℤ} (h : ¬ (3∣u ∧ 3∣b ∧ 3∣w)) :
    ∃ (j : ℕ) (z : ℤ) (c : 𝓞 K), ¬3 ∣ z ∧
    aeval alpha (U u b w) = (beta^j)^2 * ((z:𝓞 K)+alpha*c) := by
  simp only [U,map_add,map_mul,map_pow,aeval_C,aeval_X,algebraMap_int_eq, Int.coe_castRingHom]
  by_cases hw : 3∣w
  · obtain ⟨vw,hvw⟩ := remove_three hw
    by_cases hb : 3∣b
    · obtain ⟨vb,hvb⟩ := remove_three hb
      refine ⟨2,u,alpha*vb+vw,by tauto,?_⟩
      rw [hvb,hvw,show beta^2 = alpha by rfl]
      ring
    refine ⟨1,b,(u:𝓞 K)+alpha*vw,hb,?_⟩
    rw [hvw,pow_one,show beta^2 = alpha by rfl]
    ring
  refine ⟨0,w,(u:𝓞 K)*alpha+b,hw,?_⟩
  ring

theorem derivative_at {p : 𝓞 K} (hp : Prime p)
    (hd : p ∣ ((F.map (Int.castRingHom (𝓞 K))).derivative).eval alpha) :
    p ∣ 3 := by
  have h : p ∣ 3*alpha^2*(2*alpha^3-3) := by
    convert hd using 1
    simp only [F,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_X,map_ofNat,map_sub,map_add,derivative_pow,derivative_X,
      derivative_mul,eval_add,eval_sub,eval_pow,eval_mul,eval_C,eval_X,
      eval_one,Nat.reduceSub]
    norm_num
    ring
  have he : alpha^6 - 3*alpha^3 + 9 = 0 := by
    simpa only [F,map_add,map_sub,map_mul,map_pow,aeval_X,map_ofNat] using Falpha
  rcases hp.dvd_or_dvd h with h'|h'
  · rcases hp.dvd_or_dvd h' with h3|ha
    · exact h3
    exact (hp.dvd_of_dvd_pow ha).trans alpha_dvd_three
  have id : (2*alpha^3-3)^2 = -(3:𝓞 K)^3 := by linear_combination 4*he
  apply hp.dvd_of_dvd_pow (n:=3)
  rw [← dvd_neg,id.symm]
  exact h'.trans (dvd_pow_self _ (by decide))

theorem extract [IsPrincipalIdealRing (𝓞 K)] {u b w : ℤ} (h : ¬(3∣u ∧ 3∣b ∧ 3∣w))
    {g t : 𝓞 K} (he : aeval alpha (U u b w)*t = g^2)
    (hprime : ∀ p : 𝓞 K, Prime p → p ∣ aeval alpha (U u b w) → p ∣ t → p ∣ 3) :
    ∃ (r : 𝓞 K) (ε : (𝓞 K)ˣ), aeval alpha (U u b w)= ε.val*r^2 := by
  obtain ⟨j,z,c,hz,eq⟩ := ramified h
  rw [eq] at he hprime ⊢
  let v := (z:𝓞 K) + alpha*c
  by_cases hv : v=0
  · exact ⟨0,1,by change (beta^j)^2*v=_; rw [hv]; simp⟩
  have hc : IsCoprime v ((beta^j)^2*t) := by
    apply isCoprime_of_prime_dvd (fun he => hv he.1)
    intro p hp hpv hpd
    apply odd_part hz hp (c:=c) _ hpv
    rcases hp.dvd_or_dvd hpd with h'|h'
    · have hbeta := hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow h')
      exact (hbeta.trans (dvd_pow_self beta (by decide : (2:ℕ)≠0))).trans alpha_dvd_three
    exact hprime p hp (hpv.mul_left _) h'
  rw [mul_comm ((beta^j)^2),mul_assoc] at he
  obtain ⟨x,ε,hε⟩ := exists_associated_pow_of_mul_eq_pow' hc he
  refine ⟨beta^j*x,ε,?_⟩
  change (beta^j)^2*v=_
  rw [←hε]
  ring

#print axioms extract
end
end JSP546.Sextic
