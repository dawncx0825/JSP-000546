import OAI.NumberTheory.Beal.Spectral
import Mathlib.Tactic
import Mathlib.Analysis.Matrix.Normed

/-! Rational padding for the Beal spectral comparison. -/
noncomputable section
namespace JSP546
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open OAI.NumberTheory.Transcendence.Arith NumberField
open scoped Matrix Topology
open Matrix Filter

def apEnergy (a d b : ℝ) : ℝ := ((a+b*d)^2+(b*d)^2)/b

def apRows (a d b N : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℂ :=
  fun k => Sum.elim
    (fun j : Fin 2 => !![((N*a : ℝ) : ℂ), ((N*d : ℝ) : ℂ);
      ((N*(-a-2*b*d) : ℝ) : ℂ), ((N*(a/b+d) : ℝ) : ℂ)] j)
    (fun _ => 0) k

def apXi (b E N : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((1+N^2*E*(2*b) : ℝ) : ℂ), ((-(N^2*E) : ℝ) : ℂ);
     ((-(N^2*E) : ℝ) : ℂ), ((1+N^2*E/b : ℝ) : ℂ)]

def apD (b E z : ℝ) : ℝ := z^2 + z*E*(2*b+1/b) + E^2

def apNorm (b i : ℝ) : ℝ := b+(i-b)^2/b

def apQ (b E i z : ℝ) : ℝ := z*(i^2+1)+E*apNorm b i

theorem apRows_gram (a d b N : ℝ) (hb : 0 < b) :
    1 + (apRows a d b N)ᴴ * apRows a d b N = apXi b (apEnergy a d b) N := by
  have hb' : (b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      map_ofNat, apRows, apXi, apEnergy] <;>
    field_simp <;> ring

theorem apD_pos {b E z : ℝ} (hb : 0 < b) (he : 0 < E) (hz : 0 ≤ z) :
    0 < apD b E z := by
  unfold apD
  positivity

theorem apNorm_pos {b : ℝ} (hb : 0 < b) (i : ℝ) : 0 < apNorm b i := by
  unfold apNorm
  positivity

theorem apQ_pos {b E z : ℝ} (hb : 0 < b) (he : 0 < E) (hz : 0 ≤ z) (i : ℝ) :
    0 < apQ b E i z := by
  unfold apQ apNorm
  positivity

theorem apXi_det {b E N : ℝ} (hb : 0 < b) (hN : 0 < N) :
    (apXi b E N).det = ((N^4 * apD b E ((N^2)⁻¹) : ℝ) : ℂ) := by
  have hb' : (b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hN' : (N:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
  rw [apXi, Matrix.det_fin_two_of]
  unfold apD
  push_cast
  field_simp
  ring

theorem apXi_eval {b E N : ℝ} (hb : 0 < b) (hN : 0 < N) (i : ℝ) :
    (![-(i:ℂ),1] ᵥ* (apXi b E N)⁻¹) ⬝ᵥ ![-(i:ℂ),1] =
      (((N^4 * apD b E ((N^2)⁻¹))⁻¹ * (N^2 * apQ b E i ((N^2)⁻¹)) : ℝ) : ℂ) := by
  have hb' : (b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hN' : (N:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
  rw [Matrix.inv_def, Ring.inverse_eq_inv, apXi_det hb hN]
  generalize N^4 * apD b E ((N^2)⁻¹) = D
  simp [apXi, Matrix.adjugate_fin_two_of, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
    apQ, apNorm]
  field_simp
  ring

theorem apXi_j {b E N : ℝ} (hb : 0 < b) (he : 0 < E) (hN : 0 < N) :
    Real.log ‖(apXi b E N).det‖ / 2 - 2 * Real.log N =
      Real.log (apD b E ((N^2)⁻¹)) / 2 := by
  have hd := apD_pos hb he (show 0 ≤ (N^2)⁻¹ by positivity)
  rw [apXi_det hb hN, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      Real.log_mul (by positivity) hd.ne', Real.log_pow]
  norm_num
  ring

theorem apXi_fee {b E N : ℝ} (hb : 0 < b) (he : 0 < E) (hN : 0 < N)
    (F : Spectral.Flag) (i : ℝ) (ha : (fun j => (F.α j : ℂ)) = ![-(i:ℂ),1]) :
    F.fee (apXi b E N) =
      Real.log (apQ b E i ((N^2)⁻¹)) / 2 - Real.log (apD b E ((N^2)⁻¹)) / 4 := by
  have hd := apD_pos hb he (show 0 ≤ (N^2)⁻¹ by positivity)
  have hq := apQ_pos hb he (show 0 ≤ (N^2)⁻¹ by positivity) i
  unfold Spectral.Flag.fee
  dsimp only
  rw [ha, apXi_eval hb hN, apXi_det hb hN, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity),
    Real.log_mul (show (N^4 * apD b E ((N^2)⁻¹))⁻¹ ≠ 0 by positivity) (by positivity),
    Real.log_inv, Real.log_mul (by positivity) hd.ne', Real.log_mul (by positivity) hq.ne',
    Real.log_pow, Real.log_pow]
  norm_num
  ring

private theorem apSmall :
    Tendsto (fun N : ℝ => (N^2)⁻¹) atTop (𝓝 0) := by
  simpa only [inv_pow, zero_pow (by decide : (2:ℕ) ≠ 0)] using
    ((tendsto_inv_atTop_zero : Tendsto (fun z : ℝ => z⁻¹) atTop (𝓝 0)).pow 2)

private theorem apD_tendsto {b E : ℝ} :
    Tendsto (fun N : ℝ => apD b E ((N^2)⁻¹)) atTop (𝓝 (E^2)) := by
  have hc : Continuous (apD b E) := by unfold apD; fun_prop
  simpa [Function.comp_def, apD] using (hc.tendsto 0).comp apSmall

private theorem apQ_tendsto {b E : ℝ} (i : ℝ) :
    Tendsto (fun N : ℝ => apQ b E i ((N^2)⁻¹)) atTop (𝓝 (E*apNorm b i)) := by
  have hc : Continuous (apQ b E i) := by unfold apQ; fun_prop
  simpa [Function.comp_def, apQ] using (hc.tendsto 0).comp apSmall

theorem apXi_j_tendsto {b E : ℝ} (hb : 0 < b) (he : 0 < E) :
    Tendsto (fun N : ℝ => Real.log ‖(apXi b E N).det‖ / 2 - 2 * Real.log N)
      atTop (𝓝 (Real.log E)) := by
  have h := ((apD_tendsto (b:=b) (E:=E)).log (by positivity)).div_const 2
  rw [Real.log_pow, show ((2:ℕ):ℝ) * Real.log E / 2 = Real.log E by push_cast; ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with N hN
  exact (apXi_j hb he hN).symm

theorem apXi_fee_tendsto {b E : ℝ} (hb : 0 < b) (he : 0 < E)
    (F : Spectral.Flag) (i : ℝ) (ha : (fun j => (F.α j : ℂ)) = ![-(i:ℂ),1]) :
    Tendsto (fun N : ℝ => F.fee (apXi b E N)) atTop (𝓝 (Real.log (apNorm b i)/2)) := by
  have hi := apNorm_pos hb i
  have h := (((apQ_tendsto (b:=b) (E:=E) i).log (by positivity)).div_const 2).sub
    (((apD_tendsto (b:=b) (E:=E)).log (by positivity)).div_const 4)
  rw [Real.log_pow, Real.log_mul he.ne' hi.ne', show
      (Real.log E + Real.log (apNorm b i))/2 - ((2:ℕ):ℝ)*Real.log E/4 =
        Real.log (apNorm b i)/2 by push_cast; ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with N hN
  exact (apXi_fee hb he hN F i ha).symm

#print axioms apRows_gram
#print axioms apXi_j_tendsto
#print axioms apXi_fee_tendsto
end JSP546
