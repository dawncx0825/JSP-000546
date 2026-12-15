import JSP546.SexticDescent
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Int.Basic

namespace JSP546.Sextic
open Polynomial
noncomputable section

private theorem done_zero (lower : Lower) (half : Half)
    {u b w v : ℤ} (hU : Admissible u b w) (hw : 4 ∣ w) (hv : ¬ 2 ∣ v)
    (h : 2*w ∣ u*v) : w=0 := by
  have hc : IsCoprime 2 v := ⟨-(v/2),1,by omega⟩
  have all (n : ℕ) (hn : 2≤n) : 2^n ∣ w := by
    induction n, hn using Nat.le_induction with
    | base => exact hw
    | succ n hn ih =>
      apply descent lower half hU hw hn
      apply hc.pow_left.dvd_of_dvd_mul_right
      rw [pow_succ']
      exact (mul_dvd_mul_left 2 ih).trans h
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (all (w.natAbs+2) (by omega))
  rw [Int.natAbs_pow]
  exact lt_trans (by omega : w.natAbs<w.natAbs+2) (Nat.lt_two_pow_self)

private theorem admit_int {u b w t : ℤ} {G H : ℤ[X]} (hu : 2 ∣ u) (hb : ¬2∣b)
    (hw : 2 ∣ w) (ht : t≠0)
    (eq : (C t)^2*F-G^2 = U u b w * H) : Admissible u b w := by
  let ι := Int.castRingHom ℚ
  let c := C ((t:ℚ)⁻¹)
  have hc : c * C (ι t) = 1 := by
    unfold c
    rw [← map_mul]
    change C (((t:ℚ)⁻¹)*(t:ℚ)) = 1
    rw [inv_mul_cancel₀ (by exact_mod_cast ht),map_one]
  refine ⟨hu,hb,hw,c*G.map ι,c^2*H.map ι,?_⟩
  have e := congrArg (Polynomial.map ι) eq
  rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,
    Polynomial.map_pow,Polynomial.map_mul] at e
  change F.map ι - (c*G.map ι)^2 = (U u b w).map ι * (c^2*H.map ι)
  calc
    _ = c^2 * ((C (ι t))^2*F.map ι-(G.map ι)^2) := by
      rw [mul_sub,← mul_assoc,← mul_pow,hc,one_pow,one_mul,mul_pow]
    _ = _ := by rw [e]; ring

private theorem initial_linear (lower : Lower) (half : Half) {M D Y : ℤ}
    (hd : ¬2 ∣ D) (hm : 2 ∣ M)
    (eq : Y^2 = (2*M)^6-3*(2*M)^3*D^3+9*D^6) : M = 0 := by
  have h : Admissible 0 D (-(2*M)) := by
    refine admit_int (t:=D^3) (G:=C Y)
      (H:=((C D * X)^2+(C D * X)*C (2*M)+(C (2*M))^2)*
        ((C D*X)^3+(C (2*M))^3-C 3*C D^3))
      (by decide) hd (by omega) (pow_ne_zero _ (by omega)) ?_
    rw [← map_pow,← map_pow,eq]
    simp only [U,F,map_sub,map_neg,map_add,map_mul,map_pow,map_zero,map_ofNat]
    ring
  have := done_zero lower half (v:=1) h (by omega) (by decide) (by simp)
  omega

private def G₀ : ℤ[X] := X^3-2*X+3
private def R : ℤ[X] := 4*X^2-X-6

private theorem quadratic_identity {M D L Y : ℤ}
    (hL : 2*L = Y + ((2*M)^3-4*M*D^2+3*D^3))
    (eq : Y^2 = (2*M)^6-3*(2*M)^3*D^3+9*D^6) :
    let H := 2*M*D*(M-D)
    let u := -2*H*D*L
    let b := D*(L^2-4*H^2)-4*M*H*L
    let w := 6*D^3*(M-D)*(L-H)
    (C (D*L))^2*F-(C D*(C L*G₀+C H*R))^2 = U u b w*(R*(C D*X-C (2*M))) := by
  intro H u b w
  have h : D*w-2*M*b=D^2*(-2*L^2+4*L*H+H^2) := by
    dsimp [w,b,H]
    rw [show Y=2*L-((2*M)^3-4*M*D^2+3*D^3) by omega] at eq
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    linear_combination -D*(M-D)*eq
  have g : -2*M*w=D^2*(-6*L*H+6*H^2) := by dsimp [w,H]; ring
  have h' := congrArg (C : ℤ →+* ℤ[X]) h
  have g' := congrArg (C : ℤ →+* ℤ[X]) g
  have k : U u b w*(C D*X-C (2*M)) =
      C D^2*(X*(X-2))*(C L)^2-C D^2*(2*C L*C H*G₀+C H^2*R) := by
    simp only [U,u,b,G₀,R,map_mul,map_sub,map_add,map_pow,map_neg,map_ofNat] at h' g' ⊢
    linear_combination X*h'+g'
  have hi : F-G₀^2=X*(X-2)*R := by
    simp only [F,G₀,R,map_ofNat]
    ring
  rw [mul_comm R _,← mul_assoc,k,map_mul]
  linear_combination (C D*C L)^2*hi

private theorem mul_odd {x y : ℤ} (hx : ¬2 ∣ x) (hy : ¬2 ∣ y) : ¬2 ∣ x*y :=
  fun h => (Int.prime_two.dvd_or_dvd h).elim hx hy

private theorem power_odd {x : ℤ} (n : ℕ) (hx : ¬2∣x) : ¬2 ∣ x^n :=
  fun h => hx (Int.prime_two.dvd_of_dvd_pow h)

private theorem initial_quadratic (lower : Lower) (half : Half) {M D Y L : ℤ}
    (hd : ¬2 ∣ D) (hm : ¬2 ∣ M) (hlo : ¬2 ∣ L)
    (hL : 2*L = Y + ((2*M)^3-4*M*D^2+3*D^3))
    (eq : Y^2 = (2*M)^6-3*(2*M)^3*D^3+9*D^6) : M = D := by
  let H := 2*M*D*(M-D)
  let u := -2*H*D*L
  let b := D*(L^2-4*H^2)-4*M*H*L
  let w := 6*D^3*(M-D)*(L-H)
  have he : 2 ∣ H := by unfold H; rw [mul_assoc 2, mul_assoc 2]; exact dvd_mul_right _ _
  have hdiff : ¬ 2 ∣ L-H := by omega
  have hD : D ≠ 0 := by omega
  have hU : 2 ∣ u := by
    unfold u; rw [mul_assoc (-2),mul_assoc (-2)]
    exact dvd_mul_of_dvd_left (by decide : (2:ℤ) ∣ -2) _
  have hb : ¬2 ∣ b := by
    have hdl := mul_odd hd (show ¬2 ∣ L^2-4*H^2 by have := power_odd 2 hlo; omega)
    unfold b
    rw [mul_assoc 4 M H,mul_assoc 4]
    omega
  have hw : 4 ∣ w := by
    unfold w
    rw [mul_comm 6, mul_assoc (D^3) 6]
    exact (dvd_mul_of_dvd_right (show (4:ℤ) ∣ 6*(M-D) by omega) _).mul_right _
  have had : Admissible u b w :=
    admit_int hU hb (by omega) (mul_ne_zero hD (by omega)) (quadratic_identity hL eq)
  have hw0 : w=0 := done_zero lower half (v:=3*D*(L-H)) had hw
    (mul_odd (mul_odd (by decide) hd) hdiff)
    ⟨-M*L,by dsimp [u,w,H]; ring⟩
  have hneq : L-H ≠ 0 := by omega
  simp only [w,mul_eq_zero,pow_eq_zero_iff (by decide : 3≠0),hD,hneq,
    show (6:ℤ)≠0 by decide, false_or,or_false] at hw0
  exact sub_eq_zero.mp hw0

theorem even_sextic (lower : Lower) (half : Half) {M D Y : ℤ}
    (hd : ¬2 ∣ D) (eq : Y^2 = (2*M)^6-3*(2*M)^3*D^3+9*D^6) : M = 0 ∨ M = D := by
  by_cases hm : 2 ∣ M
  · exact .inl (initial_linear lower half hd hm eq)
  have hY : ¬2 ∣ Y := by
    intro hy
    apply mul_odd (by decide : ¬(2:ℤ) ∣ 9) (power_odd 6 hd)
    rw [show 9*D^6=Y^2-((2*M)^6-3*(2*M)^3*D^3) by omega]
    have hx : 2 ∣ 2*M := dvd_mul_right _ _
    exact dvd_sub (hy.trans (dvd_pow_self _ (by decide)))
      (dvd_sub (hx.trans (dvd_pow_self _ (by decide)))
        (((hx.trans (dvd_pow_self _ (by decide))).mul_left _).mul_right _))
  have hg : ¬2 ∣ (2*M)^3-4*M*D^2+3*D^3 := by
    rw [mul_pow,mul_assoc 4]
    have := power_odd 3 hd
    norm_num
    omega
  obtain ⟨L,hL,s⟩ : ∃ L : ℤ, ¬2 ∣ L ∧
      (2*L=Y+((2*M)^3-4*M*D^2+3*D^3) ∨ 2*L= -Y+((2*M)^3-4*M*D^2+3*D^3)) := by
    let g := (2*M)^3-4*M*D^2+3*D^3
    change ¬2 ∣ g at hg
    change ∃ L : ℤ, ¬2∣L ∧ (2*L=Y+g ∨ 2*L= -Y+g)
    by_cases h : 2 ∣ (Y+g)/2
    · exact ⟨(-Y+g)/2,by omega,.inr (by omega)⟩
    exact ⟨(Y+g)/2,h,.inl (by omega)⟩
  right
  rcases s with h|h
  · exact initial_quadratic lower half hd hm hL h eq
  · exact initial_quadratic lower half hd hm hL h (by rw [neg_sq]; exact eq)

#print axioms even_sextic
end
end JSP546.Sextic
