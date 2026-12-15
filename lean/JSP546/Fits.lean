import OAI.NumberTheory.Beal.SpectralBound.Inequality
import OAI.NumberTheory.Beal.Spectral.Basic
import OAI.NumberTheory.Beal.Jets.Cast
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

/-!
Placewise jet bounds for the arithmetic-progression flags in the OpenAI
Beal spectral inequality. The argument works over every number field.
-/

noncomputable section
namespace JSP546
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open OAI.NumberTheory.Transcendence.Arith NumberField
open scoped Matrix
variable {K : Type} [Field K] [NumberField K]

def apFlag (i m p : ℕ) (w : ℝ) (hw : 0 ≤ w) (hp : p.Prime) : Spectral.Flag where
  mat := !![-(i : ℤ), 1; -1, 0]
  det := by simp [Matrix.det_fin_two_of]
  w := w
  c := m * Real.log p
  d := ((m : ℝ)-1) * Real.log p
  w_nonneg := hw
  c_nonneg := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))
  d_le := mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one)
    (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))

omit [NumberField K] in
theorem apFlag_pivot (a d : K) (i m p : ℕ) (w : ℝ) (hw : 0 ≤ w) (hp : p.Prime) :
    (apFlag i m p w hw hp).pivot ![a,d] = d := by
  simp [Spectral.Flag.pivot, Spectral.Flag.β, apFlag]

omit [NumberField K] in
theorem apFlag_slope (a d : K) (i m p : ℕ) (w : ℝ) (hw : 0 ≤ w) (hp : p.Prime) :
    (apFlag i m p w hw hp).slope ![a,d] = -((a+i*d)/d) := by
  rw [Spectral.Flag.slope, apFlag_pivot, ← neg_div]
  apply congrArg (· / d)
  simp [Spectral.Flag.cross, Spectral.Flag.α, apFlag]
  ring

theorem apFlag_fits (v : FinPlace K) {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (i : ℕ) (hpd : ¬v.resPrime.val ∣ d) (w : ℝ) (hw : 0 ≤ w) :
    (apFlag i ((a+i*d).factorization v.resPrime.val) v.resPrime.val w hw
      v.resPrime.property).Fits v ![(a:K),(d:K)] := by
  have hp := v.resPrime.property
  have hu : Real.log (v.resPrime.val : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  constructor
  · rw [apFlag_pivot]
    exact_mod_cast hd.ne'
  rw [apFlag_slope, map_neg, map_div₀, map_add, map_mul, map_natCast, map_natCast, map_natCast]
  have hx := JExact.natCast (p := v.resPrime.val) (n := a+i*d) (by omega)
  have hy := JExact.natCast (p := v.resPrime.val) hd.ne'
  have he := (hx.div_loss hy).bound.neg
  rw [padicValNat.eq_zero_of_not_dvd hpd, Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_mul] at he
  simpa only [apFlag, mul_div_cancel_right₀ _ hu, Nat.factorization_def _ hp] using he

theorem apFlag_fits_scaled (v : FinPlace K) {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (h : a.Coprime d) (i : ℕ) (hm : 0 < (a+i*d).factorization v.resPrime.val)
    (w : ℝ) (hw : 0 ≤ w) {N : K} (hN : N ≠ 0) :
    (apFlag i ((a+i*d).factorization v.resPrime.val) v.resPrime.val w hw
      v.resPrime.property).Fits v (N • ![(a:K),(d:K)]) := by
  have hp := v.resPrime.property
  have hdiv : v.resPrime.val ∣ a+i*d := by
    simpa using (hp.pow_dvd_iff_le_factorization (show a+i*d ≠ 0 by omega)).mpr
      (show 1 ≤ _ from hm)
  have hc := Nat.Coprime.of_dvd_left hdiv ((Nat.coprime_add_mul_right_left a d i).mpr h)
  exact (apFlag_fits v ha hd i (hp.coprime_iff_not_dvd.mp hc) w hw).smul hN

private theorem jet_div_unit {p u v : ℕ} [Fact p.Prime] (hp : ¬p ∣ v) :
    JBound ((u : PadicAlgCl p) / (v : PadicAlgCl p)) 0 0 := by
  have hv : v ≠ 0 := fun e => hp (e.symm ▸ dvd_zero p)
  have he := (JBound.natCast (p := p) v).exact (VExact.natCast hv)
  rw [padicValNat.eq_zero_of_not_dvd hp, Nat.cast_zero] at he
  simpa using (JBound.natCast u).div he

def apNull (a p : ℕ) : Spectral.Flag where
  mat := if p ∣ a then !![0, 1; -1, 0] else !![1, 0; 0, 1]
  det := by split <;> simp [Matrix.det_fin_two_of]
  w := 0
  c := 0
  d := 0
  w_nonneg := le_rfl
  c_nonneg := le_rfl
  d_le := le_rfl

theorem apNull_null (a p : ℕ) : (apNull a p).Null := ⟨rfl,rfl,rfl⟩

theorem apNull_fits (v : FinPlace K) {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (h : a.Coprime d) :
    (apNull a v.resPrime.val).Fits v ![(a:K),(d:K)] := by
  by_cases hp : v.resPrime.val ∣ a
  · have hpd := v.resPrime.property.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hp h)
    have hdK : (d:K) ≠ 0 := by exact_mod_cast hd.ne'
    simpa [Spectral.Flag.Fits, Spectral.Flag.slope, Spectral.Flag.pivot, Spectral.Flag.cross,
      Spectral.Flag.α, Spectral.Flag.β, apNull, hp, hdK, neg_div] using
      (jet_div_unit (u := a) hpd).neg
  · have haK : (a:K) ≠ 0 := by exact_mod_cast ha.ne'
    simpa [Spectral.Flag.Fits, Spectral.Flag.slope, Spectral.Flag.pivot, Spectral.Flag.cross,
      Spectral.Flag.α, Spectral.Flag.β, apNull, hp, haK] using
      (jet_div_unit (u := d) hp)

/-- At each prime a single index, an arbitrary nonnegative weight, and a
maximality-independent choice to ignore orders below two. -/
def apChoice (a d : ℕ) (idx : ℕ → ℕ) (weight : ℕ → ℝ) (hw : ∀ p, 0 ≤ weight p)
    (p : Nat.Primes) : Spectral.Flag :=
  if 2 ≤ (a+idx p.val*d).factorization p.val then
    apFlag (idx p.val) ((a+idx p.val*d).factorization p.val) p.val (weight p.val)
      (hw p.val) p.property
  else apNull a p.val

theorem apChoice_fits (v : FinPlace K) {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (h : a.Coprime d) (idx : ℕ → ℕ) (weight : ℕ → ℝ) (hw : ∀ p, 0 ≤ weight p)
    {N : K} (hN : N ≠ 0) :
    (apChoice a d idx weight hw v.resPrime).Fits v (N • ![(a:K),(d:K)]) := by
  unfold apChoice
  split
  · exact apFlag_fits_scaled v ha hd h _ (by omega) _ _ hN
  · exact (apNull_fits v ha hd h).smul hN

theorem apChoice_fits_integral (v : FinPlace K) {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (h : a.Coprime d) (idx : ℕ → ℕ) (weight : ℕ → ℝ) (hw : ∀ p, 0 ≤ weight p)
    {N : ℕ} (hN : N ≠ 0) :
    (apChoice a d idx weight hw v.resPrime).Fits v
      (fun i => ((![((N*a:ℕ) : 𝓞 K), ((N*d:ℕ) : 𝓞 K)] i) : K)) := by
  have hz : (fun i => ((![((N*a:ℕ) : 𝓞 K), ((N*d:ℕ) : 𝓞 K)] i) : K)) =
      (N:K) • ![(a:K),(d:K)] := by
    funext i
    fin_cases i <;> simp
  rw [hz]
  exact apChoice_fits v ha hd h idx weight hw (by exact_mod_cast hN)

#print axioms OAI.NumberTheory.Beal.Spectral.inequality
#print axioms apFlag_fits_scaled
#print axioms apNull_fits
#print axioms apChoice_fits_integral
end JSP546
