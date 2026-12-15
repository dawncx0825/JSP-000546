import OAI.NumberTheory.Beal.QuarticCube.Progression
import OAI.NumberTheory.Beal.Eisenstein.TwoCube
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
A descent for x³ + y³ = 18 z³, with coprime integral x and y.
We use the Eisenstein integers and primitive factorization from OpenAI/math.
-/
namespace JSP546.CubeEighteen
open OAI.NumberTheory.Beal Eisenstein QuadraticAlgebra

private theorem cube_im (b : Eisenstein) :
    (b^3).im = 3*b.re*b.im*(b.re-b.im) := by
  simp [pow_succ]
  ring

private theorem absorb {a b : Eisenstein} (hc : IsCoprime a.re a.im)
    (hi : 2 ∣ a.im) (ha : Associated (b ^ 3) a) :
    ∃ w : Eisenstein, a = w^3 := by
  have hn : ¬ 2 ∣ a.re := by
    intro hr
    obtain ⟨u,v,e⟩ := hc
    have h1 := dvd_add (dvd_mul_of_dvd_right hr u) (dvd_mul_of_dvd_right hi v)
    rw [e] at h1
    exact (by decide : ¬(2:ℤ)∣1) h1
  obtain ⟨u,hu⟩ := ha.symm
  have h : 2 ∣ (a*(u:Eisenstein)).im := by
    rw [hu,cube_im]
    by_cases he : 2∣b.re
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right he _) _) _
    by_cases hi : 2∣b.im
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hi _) _
    exact dvd_mul_of_dvd_right (by omega) _
  rcases unit_cases u.isUnit with he|he|he|he|he|he <;> rw [he] at h hu
  · exact ⟨b,by simpa using hu⟩
  · exact ⟨-b,by rw [(by decide : Odd 3).neg_pow,← hu,mul_neg_one,neg_neg]⟩
  all_goals simp [sq] at h
  all_goals omega

private theorem param {x y z : ℤ} (hc : IsCoprime x y)
    (he : x^3+y^3 = 18*z^3) :
    ∃ r s t : ℤ, IsCoprime r s ∧ 3*t ∣ z ∧ r*s*(r-s)=18*t^3 := by
  have hd : 3 ∣ x+y := by
    have hx := QuarticCube.cube3 x
    have hy := QuarticCube.cube3 y
    omega
  obtain ⟨e,a,_,he3,ha,hn,_⟩ := Eisenstein.pair hc
  have hc' := Eisenstein.pair_coprime ha hn
  rw [he3.mpr hd,pow_one] at ha
  have hq : x^2 - x*y + y^2 = 3*a.norm := by
    calc
      _ = (ω * (x : Eisenstein) + ω^2 * (y : Eisenstein)).norm := by
        simp [norm_def,sq]; ring
      _ = _ := by rw [ha,map_mul,sqrtm3_norm]
  have hd2 : 2 ∣ x+y := by
    have hx := QuarticCube.cube4 x
    have hy := QuarticCube.cube4 y
    omega
  obtain ⟨k,hk⟩ := (show 6∣x+y by omega)
  have hp : a.norm * (x+y) = 6*z^3 := by
    apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
    linear_combination he - (x+y)*hq
  rw [hk,mul_left_comm] at hp
  rw [hk] at hn
  have hp' := mul_left_cancel₀ (by decide : (6:ℤ) ≠ 0) hp
  obtain ⟨⟨n,hn'⟩,t,ht⟩ := Int.eq_pow_of_mul_eq_pow_odd hn.of_mul_right_right (by decide) hp'
  have htz : t ∣ z := (Int.pow_dvd_pow_iff (by decide : 3 ≠ 0)).mp
    (by rw [← hp',← ht]; exact dvd_mul_left _ _)
  have hz : a * star a = (n:Eisenstein)^3 := by rw [← cast_norm,hn',Int.cast_pow]
  obtain ⟨b,hb⟩ := exists_associated_pow_of_mul_eq_pow' hc' hz
  have hai : x+y = 3*a.im := by
    have hre := congrArg re ha
    have him := congrArg im ha
    simp [sqrtm3,sq] at hre him
    omega
  have hal : 2 ∣ a.im := by omega
  obtain ⟨w,hw⟩ := absorb (coprime_coord hc') hal hb
  rw [hw,star_pow, IsCoprime.pow_iff (by decide) (by decide)] at hc'
  rw [hw,cube_im] at hai
  have ht3 : 3 ∣ t := by
    apply Int.prime_three.dvd_of_dvd_pow (n:=3)
    rw [show 3*(3*w.re*w.im*(w.re-w.im)) = 9*(w.re*w.im*(w.re-w.im)) by ring] at hai
    omega
  obtain ⟨T,hT⟩ := ht3
  rw [hT] at htz ht
  refine ⟨w.re,w.im,T,coprime_coord hc',htz,?_⟩
  rw [mul_pow] at ht
  rw [show 3*(3*w.re*w.im*(w.re-w.im)) = 9*(w.re*w.im*(w.re-w.im)) by ring] at hai
  omega

private def Bad (z : ℤ) : Prop :=
  z ≠ 0 ∧ ∃ x y : ℤ, IsCoprime x y ∧ x^3+y^3 = 18*z^3

private theorem split_even {x y t : ℤ} (hc : IsCoprime x y) (he : 2 ∣ x)
    (h : x*y=2*t^3) : ∃ X Y : ℤ, x=2*X^3 ∧ y=Y^3 := by
  obtain ⟨r,hr⟩ := he
  rw [hr] at h hc
  rw [mul_assoc] at h
  obtain ⟨⟨X,hX⟩,Y,hY⟩ := Int.eq_pow_of_mul_eq_pow_odd hc.of_mul_left_right (by decide)
    (mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0) h)
  exact ⟨X,Y,by rw [hr,hX],hY⟩

private theorem mod_nine (x : ℤ) : x^3%9 = 0 ∨ x^3%9 = 1 ∨ x^3%9 = 8 := by
  rw [QuarticCube.pow_rem]
  have h1 : 0 ≤ x%9 := by omega
  have h2 : x%9 ≤ 8 := by omega
  interval_cases x%9 <;> decide

private theorem split_impossible {u v w t : ℤ} (hu : 9 ∣ u) (hv : 2 ∣ v)
    (hc : IsCoprime u v) (hw : IsCoprime u w) (hc' : IsCoprime v w)
    (he : u=v+w) (hp : u*v*w=18*t^3) : False := by
  obtain ⟨a,ha⟩ := hu
  have h1 := hc.of_isCoprime_of_dvd_left (show a∣u by rw [ha]; exact dvd_mul_left _ _)
  have h2 := hw.of_isCoprime_of_dvd_left (show a∣u by rw [ha]; exact dvd_mul_left _ _)
  have h3 : v*(a*w)=2*t^3 := by
    rw [ha] at hp
    apply mul_left_cancel₀ (by decide : (9:ℤ) ≠ 0)
    linear_combination hp
  obtain ⟨X,Y,hX,hY⟩ := split_even (h1.symm.mul_right hc') hv h3
  obtain ⟨_,Z,hZ⟩ := Int.eq_pow_of_mul_eq_pow_odd h2 (by decide) hY
  have hv3 : 3 ∣ v := by
    have := mod_nine X
    have := mod_nine Z
    omega
  have h4 := hc.of_isCoprime_of_dvd_left (show 3∣u by omega)
  exact (Int.prime_three.coprime_iff_not_dvd.mp h4) hv3


private theorem finish {u v t z : ℤ} (hc : IsCoprime u v) (hu : 3 ∣ u)
    (ht : u*v*(u-v) = 18*t^3) (htz : 3*t ∣ z) (hz : z ≠ 0) :
    ∃ Z : ℤ, Z.natAbs < z.natAbs ∧ Bad Z := by
  have hcv : IsCoprime v (u-v) := by
    simpa [sub_eq_add_neg] using hc.symm.add_mul_left_right (-1)
  have hcu : IsCoprime u (u-v) := by
    simpa [sub_eq_add_neg,add_comm] using hc.neg_right.add_mul_left_right 1
  have hcvw := hc.mul_right hcu
  have h9 : (9:ℤ) ∣ u := by
    have h : IsCoprime ((3:ℤ)^2) (v*(u-v)) := (hcvw.of_isCoprime_of_dvd_left hu).pow_left
    apply h.dvd_of_dvd_mul_right
    rw [← mul_assoc,ht]
    exact dvd_mul_of_dvd_left (by decide) _
  have hu2 : 2 ∣ u := by
    by_contra! hn
    by_cases hv : 2 ∣ v
    · exact split_impossible h9 hv hc hcu hcv (by omega) ht
    have h' : u*(u-v)*v = 18*t^3 := by rw [← ht]; ring
    exact split_impossible h9 (by omega) hcu hc hcv.symm (by omega) h'
  obtain ⟨a,ha⟩ := (show 18 ∣ u by omega)
  have hca := hcvw.of_isCoprime_of_dvd_left (show a ∣ u by rw [ha]; exact dvd_mul_left _ _)
  have hap : a*(v*(u-v))=t^3 := by
    apply mul_left_cancel₀ (by decide : (18:ℤ) ≠ 0)
    rw [← ht, ← mul_assoc, ← ha, ← mul_assoc]
  obtain ⟨⟨Z,hZ⟩,B,hB⟩ := Int.eq_pow_of_mul_eq_pow_odd hca (by decide) hap
  obtain ⟨⟨X,hX⟩,Y,hY⟩ := Int.eq_pow_of_mul_eq_pow_odd hcv (by decide) hB
  have hdiv : Z ∣ t := (Int.pow_dvd_pow_iff (by decide : 3 ≠ 0)).mp
    (by rw [← hZ,← hap]; exact dvd_mul_right _ _)
  have dz := (mul_dvd_mul_left (3:ℤ) hdiv).trans htz
  have Zne : Z ≠ 0 := by rintro rfl; simp [hz] at dz
  have hlt := Nat.le_of_dvd (by omega) (Int.natAbs_dvd_natAbs.mpr dz)
  rw [Int.natAbs_mul] at hlt
  norm_num at hlt
  rw [hY,hX,IsCoprime.pow_iff (by decide) (by decide)] at hcv
  exact ⟨Z,by omega,Zne,X,Y,hcv,by omega⟩

private theorem step {z : ℤ} (h : Bad z) : ∃ Z : ℤ, Z.natAbs < z.natAbs ∧ Bad Z := by
  obtain ⟨hz,x,y,hc,he⟩ := h
  obtain ⟨r,s,t,hc',htz,hp⟩ := param hc he
  have hd : 3 ∣ r*s*(r-s) := by rw [hp]; exact dvd_mul_of_dvd_left (by decide) _
  have ht : 3*(-t) ∣ z := by rw [mul_neg]; exact neg_dvd.mpr htz
  rcases Int.prime_three.dvd_mul.mp hd with h1|h2
  · rcases Int.prime_three.dvd_mul.mp h1 with hr|hs
    · exact finish hc' hr hp htz hz
    · exact finish hc'.symm hs (t:=-t) (by linear_combination -hp) ht hz
  · have hco : IsCoprime (r-s) r := by
      simpa [sub_eq_add_neg,add_comm] using hc'.symm.neg_left.add_mul_left_left 1
    exact finish hco h2 (t:=-t) (by linear_combination -hp) ht hz

theorem descent {x y z : ℤ} (hc : IsCoprime x y) (hz : z ≠ 0)
    (he : x^3+y^3 = 18*z^3) : False := by
  suffices ∀ t : ℤ, ¬ Bad t from this z ⟨hz,x,y,hc,he⟩
  intro t
  induction t using (measure Int.natAbs).wf.induction with
  | h t ih =>
    intro ht
    obtain ⟨t',hlt,h'⟩ := step ht
    exact ih t' hlt h'

#print axioms descent
end JSP546.CubeEighteen
