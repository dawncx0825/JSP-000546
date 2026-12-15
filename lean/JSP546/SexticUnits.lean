import JSP546.SexticDirichlet
import JSP546.SexticResidues

/-! Three independent units modulo squares. -/
namespace JSP546.Sextic
open NumberField
noncomputable section

private def V : (𝓞 K)ˣ := by
  let t := beta
  let v := 25-18*t-16*t^3+4*t^4+4*t^5
  let w := -215+114*t+84*t^2+88*t^3-100*t^4-4*t^5
  have e : v*w=1 := by
    dsimp [v,w,t]
    linear_combination (-1792+2240*beta+16*beta^2-416*beta^3-16*beta^4)*Pbeta
  exact ⟨v,w,e,(mul_comm _ _).trans e⟩

private def W : (𝓞 K)ˣ := by
  let t := beta
  let v := 25+24*t+12*t^2-16*t^3-14*t^4-8*t^5
  let w := -215+72*t+72*t^2+88*t^3+14*t^4-76*t^5
  have e : v*w=1 := by
    dsimp [v,w,t]
    linear_combination (-1792-1120*beta+316*beta^2+952*beta^3+608*beta^4)*Pbeta
  exact ⟨v,w,e,(mul_comm _ _).trans e⟩

def E (i : Bits) : (𝓞 K)ˣ := (-1)^i.1.val * V^i.2.1.val * W^i.2.2.val

def tag (i : Bits) : 𝓞 K :=
  i.1.val+i.2.1.val*beta+i.2.2.val*beta^4

private def Near (u : (𝓞 K)ˣ) (x : 𝓞 K) : Prop := ∃ h : 𝓞 K, u.val = 1+2*x+4*h

private theorem Near.mul {u v : (𝓞 K)ˣ} {x y : 𝓞 K}
    (hu : Near u x) (hv : Near v y) : Near (u*v) (x+y) := by
  obtain ⟨h,hh⟩ := hu
  obtain ⟨k,hk⟩ := hv
  refine ⟨h+k+(x+2*h)*(y+2*k),?_⟩
  rw [Units.val_mul,hh,hk]
  ring

private theorem Near.bit {u : (𝓞 K)ˣ} {x : 𝓞 K} (hu : Near u x) (i : Fin 2) :
    Near (u^i.val) (i.val*x) := by
  fin_cases i
  · simp [Near]
  · simpa using hu

theorem E_tag (i : Bits) : ∃ h : 𝓞 K, (E i).val=1+2*tag i+4*h := by
  have h1 : Near (-1) 1 := ⟨-1,by norm_num⟩
  have hv : Near V beta := by
    refine ⟨6-5*beta-4*beta^3+beta^4+beta^5,?_⟩
    change 25-18*beta-16*beta^3+4*beta^4+4*beta^5=_
    ring
  have hw : Near W (beta^4) := by
    refine ⟨6+6*beta+3*beta^2-4*beta^3-4*beta^4-2*beta^5,?_⟩
    change 25+24*beta+12*beta^2-16*beta^3-14*beta^4-8*beta^5=_
    ring
  simpa only [Near,mul_one,E,tag] using
    ((h1.bit i.1).mul (hv.bit i.2.1)).mul (hw.bit i.2.2)

theorem E_odd (hp : Prime (2:𝓞 K)) (i j : Bits) (y : (𝓞 K)ˣ)
    (h : E i=E j*y^2) : i=j := by
  obtain ⟨v,hv⟩ := E_tag i
  obtain ⟨w,hw⟩ := E_tag j
  rw [h,Units.val_mul,Units.val_pow_eq_pow_val,hw] at hv
  have hy : 2 ∣ y.val-1 := by
    apply hp.dvd_of_dvd_pow (n:=2)
    refine ⟨tag i+2*v-(tag j+2*w)*y.val^2-y.val+1,?_⟩
    linear_combination hv
  obtain ⟨u,hu⟩ := hy
  rw [sub_eq_iff_eq_add.mp hu] at hv
  have ht : 2 ∣ tag i-tag j := by
    refine ⟨w-v+(u^2+u)*(1+2*tag j+4*w),?_⟩
    apply mul_left_cancel₀ hp.ne_zero
    linear_combination -hv
  have hi := four_independent hp ((i.1.val:ℤ)-j.1.val)
    ((i.2.1.val:ℤ)-j.2.1.val) 0 ((i.2.2.val:ℤ)-j.2.2.val) (by
      convert ht using 1
      push_cast
      unfold tag
      ring)
  apply Prod.ext
  · apply Fin.ext; omega
  apply Prod.ext <;> apply Fin.ext <;> omega

theorem all_units (hp : Prime (2:𝓞 K)) (hr : NumberField.Units.rank K=2)
    (u : (𝓞 K)ˣ) : ∃ i y, u=E i*y^2 := complete_basis hr E (E_odd hp) u

#print axioms all_units
end
end JSP546.Sextic
