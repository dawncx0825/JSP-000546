import OAI.NumberTheory.Beal.QuarticCube.Progression
import OAI.NumberTheory.Beal.Eisenstein.TwoCube
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
A descent for x³ + y³ = 3 z³, with coprime integral x and y.
We use the Eisenstein integers and primitive factorization from OpenAI/math.
-/
namespace JSP546.CubeThree
open OAI.NumberTheory.Beal Eisenstein QuadraticAlgebra

private theorem cube_im (b : Eisenstein) :
    (b^3).im = 3*b.re*b.im*(b.re-b.im) := by
  simp [pow_succ]
  ring

private theorem absorb {a b : Eisenstein} (hc : IsCoprime a.re a.im)
    (hi : 3 ∣ a.im) (ha : Associated (b ^ 3) a) :
    ∃ w : Eisenstein, a = w^3 := by
  have hn : ¬ 3 ∣ a.re := by
    intro hr
    obtain ⟨u,v,e⟩ := hc
    have h1 := dvd_add (dvd_mul_of_dvd_right hr u) (dvd_mul_of_dvd_right hi v)
    rw [e] at h1
    exact (by decide : ¬(3:ℤ)∣1) h1
  obtain ⟨u,hu⟩ := ha.symm
  have h : 3 ∣ (a*(u:Eisenstein)).im := by
    rw [hu,cube_im]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  rcases unit_cases u.isUnit with he|he|he|he|he|he <;> rw [he] at h hu
  · exact ⟨b,by simpa using hu⟩
  · exact ⟨-b,by rw [(by decide : Odd 3).neg_pow,← hu,mul_neg_one,neg_neg]⟩
  all_goals simp [sq] at h
  all_goals omega

private theorem param {x y z : ℤ} (hc : IsCoprime x y)
    (he : x^3+y^3 = 3*z^3) :
    ∃ r s t : ℤ, IsCoprime r s ∧ 3 ∣ t ∧ t ∣ z ∧ 9*r*s*(r-s)=t^3 := by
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
  have hp : a.norm * (x+y) = z^3 := by
    apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
    linear_combination he - (x+y)*hq
  obtain ⟨⟨n,hn'⟩,t,ht⟩ := Int.eq_pow_of_mul_eq_pow_odd hn (by decide) hp
  have ht3 : 3 ∣ t := Int.prime_three.dvd_of_dvd_pow (ht ▸ hd)
  have htz : t ∣ z := (Int.pow_dvd_pow_iff (by decide : 3 ≠ 0)).mp
    (by rw [← hp,← ht]; exact dvd_mul_left _ _)
  have hz : a * star a = (n:Eisenstein)^3 := by rw [← cast_norm,hn',Int.cast_pow]
  obtain ⟨b,hb⟩ := exists_associated_pow_of_mul_eq_pow' hc' hz
  have hai : x+y = 3*a.im := by
    have hre := congrArg re ha
    have him := congrArg im ha
    simp [sqrtm3,sq] at hre him
    omega
  have hal : 3 ∣ a.im := by
    have : (27:ℤ) ∣ t^3 := pow_dvd_pow_of_dvd ht3 3
    omega
  obtain ⟨w,hw⟩ := absorb (coprime_coord hc') hal hb
  rw [hw,star_pow, IsCoprime.pow_iff (by decide) (by decide)] at hc'
  refine ⟨w.re,w.im,t,coprime_coord hc',ht3,htz,?_⟩
  rw [hw,cube_im] at hai
  linear_combination ht - hai


private def Bad (z : ℤ) : Prop :=
  z ≠ 0 ∧ ∃ x y : ℤ, IsCoprime x y ∧ x^3+y^3 = 3*z^3

private theorem finish {u v t z : ℤ} (hc : IsCoprime u v) (hu : 3 ∣ u)
    (ht : 9*u*v*(u-v) = t^3) (htz : t ∣ z) (hz : z ≠ 0) :
    ∃ Z : ℤ, Z.natAbs < z.natAbs ∧ Bad Z := by
  have hcv : IsCoprime v (u-v) := by
    simpa [sub_eq_add_neg] using hc.symm.add_mul_left_right (-1)
  have hcu : IsCoprime u (u-v) := by
    simpa [sub_eq_add_neg,add_comm] using hc.neg_right.add_mul_left_right 1
  have hcc : IsCoprime (9*u) (v*(u-v)) := by
    have h := hc.mul_right hcu
    have h3 := h.of_isCoprime_of_dvd_left hu
    exact (show IsCoprime ((3:ℤ)^2) (v*(u-v)) from h3.pow_left).mul_left h
  obtain ⟨⟨A,hA⟩,B,hB⟩ := Int.eq_pow_of_mul_eq_pow_odd hcc (by decide : Odd 3)
    (show 9*u*(v*(u-v))=t^3 by rw [← ht]; ring)
  obtain ⟨⟨X,hX⟩,Y,hY⟩ := Int.eq_pow_of_mul_eq_pow_odd hcv (by decide) hB
  have d : 3 ∣ A := Int.prime_three.dvd_of_dvd_pow (show 3∣A^3 by
    rw [← hA]; exact dvd_mul_of_dvd_left (by decide) _)
  have hdiv : A ∣ t := (Int.pow_dvd_pow_iff (by decide : 3 ≠ 0)).mp
    (by rw [← hA,← ht]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  obtain ⟨Z,hZ⟩ := d
  have dz := hdiv.trans htz
  rw [hZ] at dz
  have Zne : Z ≠ 0 := by rintro rfl; simp [hz] at dz
  have hlt := Nat.le_of_dvd (by omega) (Int.natAbs_dvd_natAbs.mpr dz)
  rw [Int.natAbs_mul] at hlt
  norm_num at hlt
  rw [hY,hX,IsCoprime.pow_iff (by decide) (by decide)] at hcv
  refine ⟨Z,by omega,Zne,X,Y,hcv,?_⟩
  rw [hZ,mul_pow] at hA
  omega

private theorem step {z : ℤ} (h : Bad z) : ∃ Z : ℤ, Z.natAbs < z.natAbs ∧ Bad Z := by
  obtain ⟨hz,x,y,hc,he⟩ := h
  obtain ⟨r,s,t,hc',ht,htz,hp⟩ := param hc he
  have hd : 3 ∣ r*s*(r-s) := by
    have h1 : (27:ℤ) ∣ t^3 := pow_dvd_pow_of_dvd ht 3
    rw [show 9*r*s*(r-s)=9*(r*s*(r-s)) by ring] at hp
    omega
  rcases Int.prime_three.dvd_mul.mp hd with h1|h2
  · rcases Int.prime_three.dvd_mul.mp h1 with hr|hs
    · exact finish hc' hr hp htz hz
    · exact finish hc'.symm hs (t:=-t) (by rw [neg_pow,← hp]; ring) (neg_dvd.mpr htz) hz
  · have hco : IsCoprime (r-s) r := by
      simpa [sub_eq_add_neg,add_comm] using hc'.symm.neg_left.add_mul_left_left 1
    exact finish hco h2 (t:=-t) (by rw [neg_pow,← hp]; ring) (neg_dvd.mpr htz) hz

theorem descent {x y z : ℤ} (hc : IsCoprime x y) (hz : z ≠ 0)
    (he : x^3+y^3 = 3*z^3) : False := by
  suffices ∀ t : ℤ, ¬ Bad t from this z ⟨hz,x,y,hc,he⟩
  intro t
  induction t using (measure Int.natAbs).wf.induction with
  | h t ih =>
    intro ht
    obtain ⟨t',hlt,h'⟩ := step ht
    exact ih t' hlt h'

#print axioms descent
end JSP546.CubeThree
