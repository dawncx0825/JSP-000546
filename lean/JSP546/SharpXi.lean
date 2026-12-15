import JSP546.Transfer
import OAI.NumberTheory.Beal.Spectral
import Mathlib.Tactic
import Mathlib.Analysis.Matrix.Normed

/-! Rational padding for the Beal spectral comparison. -/
noncomputable section
namespace JSP546.Sharp
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open OAI.NumberTheory.Transcendence.Arith NumberField
open scoped Matrix Topology
open Matrix Filter

def apEnergy (a d b : ℝ) : ℝ := ((a+2*b*d)^2+(b*d)^2)/b

def apRows (a d b N : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℂ :=
  fun k => Sum.elim
    (fun j : Fin 2 => !![((N*a : ℝ) : ℂ), ((N*d : ℝ) : ℂ);
      ((N*(-2*a-5*b*d) : ℝ) : ℂ), ((N*(a/b+2*d) : ℝ) : ℂ)] j)
    (fun _ => 0) k

def apXi (b E N : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((1+N^2*E*(5*b) : ℝ) : ℂ), ((-(2*N^2*E) : ℝ) : ℂ);
     ((-(2*N^2*E) : ℝ) : ℂ), ((1+N^2*E/b : ℝ) : ℂ)]

def apD (b E z : ℝ) : ℝ := z^2 + z*E*(5*b+1/b) + E^2

def apNorm (b i : ℝ) : ℝ := b+(i-2*b)^2/b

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
end JSP546.Sharp

/-! Integral padding and the arithmetic-progression spectral inputs. -/
noncomputable section
namespace JSP546.Sharp
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open OAI.NumberTheory.Transcendence.Arith NumberField
open scoped Matrix Topology
open Matrix Filter

variable (K : Type) [Field K] [NumberField K]

def apL (a d n h : ℕ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) (𝓞 K) :=
  fun k => Sum.elim
    (fun j : Fin 2 => !![((h*4*n*a:ℕ) : 𝓞 K), ((h*4*n*d:ℕ) : 𝓞 K);
      -((h*n*(8*a+5*n*d):ℕ) : 𝓞 K), ((16*h*a+8*h*n*d:ℕ) : 𝓞 K)] j)
    (fun _ => 0) k

variable {K}

theorem apL_map (a d n h : ℕ) (hn : 0 < n) (σ : K →+* ℂ) :
    (apL K a d n h).map (fun x => σ x) =
      apRows a d ((n:ℝ)/4) ((h*4*n:ℕ):ℝ) := by
  have hp : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  ext k i : 1
  rcases k with k | k
  · fin_cases k <;> fin_cases i <;>
      simp [Matrix.map_apply, apRows, apL, map_ofNat] <;> field_simp <;> ring
  · simp [Matrix.map_apply, apRows, apL]

variable {a d n : ℕ} (ha : 0 < a) (hd : 0 < d) (hc : a.Coprime d)
  (hn : 0 < n) (B : Band) (idx : ℕ → ℕ) (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p)
  (hs : Stable B (fun v : FinPlace K => apChoice a d idx w hw v.resPrime))
  (hf : {v : FinPlace K | ¬(apChoice a d idx w hw v.resPrime).Null}.Finite)

def apInput (k : ℕ) : Input K where
  band := B
  x := ![(((k+1)*4*n*a:ℕ):𝓞 K), (((k+1)*4*n*d:ℕ):𝓞 K)]
  x_ne_zero := by
    intro he
    have h0 := congrFun he 0
    have hx : ((k+1)*4*n*a:ℕ) ≠ 0 := by positivity
    exact (Nat.cast_ne_zero (R := 𝓞 K) |>.mpr hx) h0
  flag := fun v => apChoice a d idx w hw v.resPrime
  fits := fun v => apChoice_fits_integral v ha hd hc idx w hw (N := (k+1)*4*n) (by positivity)
  stable := hs
  finite := hf
  m := 2
  L := apL K a d n (k+1)
  slot := fun _ => .inl 0
  slot_eq := by intro τ i; fin_cases i <;> simp [apL,map_ofNat]
  Ldummy := by intro i j; rfl


local notation "P" => apInput ha hd hc hn B idx w hw hs hf
local notation "E" => apEnergy a d ((n:ℝ)/4)
local notation "N" => fun k : ℕ => (((k+1)*4*n:ℕ):ℝ)

theorem apInput_Xi (k : ℕ) (σ : K →+* ℂ) :
    (P k).Xi σ = apXi ((n:ℝ)/4) E (N k) := by
  change 1 + ((apL K a d n (k+1)).map (fun x => σ x))ᴴ *
    ((apL K a d n (k+1)).map (fun x => σ x)) = _
  rw [apL_map _ _ _ _ hn]
  exact apRows_gram _ _ _ _ (by positivity)

theorem apInput_j (k : ℕ) :
    (P k).j = Real.log ‖(apXi ((n:ℝ)/4) E (N k)).det‖ / 2 := by
  unfold Input.j
  simp only [apInput_Xi, Finset.expect_const Finset.univ_nonempty]

theorem apInput_S (k : ℕ) (v : FinPlace K) :
    (P k).S v = (apChoice a d idx w hw v.resPrime).fee (apXi ((n:ℝ)/4) E (N k)) := by
  unfold Input.S
  simp only [apInput_Xi, Finset.expect_const Finset.univ_nonempty]
  rfl

include hn in
theorem apScale_tendsto : Tendsto N atTop atTop := by
  refine tendsto_natCast_atTop_atTop.comp ?_
  exact tendsto_atTop_mono (f := fun m : ℕ => m)
    (fun k => le_trans (le_trans (Nat.le_succ k) (Nat.le_mul_of_pos_right _ (show 0<4 by decide))) (Nat.le_mul_of_pos_right _ hn)) tendsto_id

include ha hd hn in
theorem apEnergy_nat_pos : 0 < E := by
  unfold apEnergy
  positivity

theorem apInput_j_tendsto :
    Tendsto (fun k => (P k).j - 2 * Real.log (N k)) atTop (𝓝 (Real.log E)) := by
  simp only [apInput_j]
  exact (apXi_j_tendsto (by positivity) (apEnergy_nat_pos ha hd hn)).comp (apScale_tendsto hn)

theorem apInput_S_tendsto (v : FinPlace K)
    (h2 : 2 ≤ (a + idx v.resPrime.val * d).factorization v.resPrime.val) :
    Tendsto (fun k => (P k).S v) atTop
      (𝓝 (Real.log (apNorm ((n:ℝ)/4) (idx v.resPrime.val)) / 2)) := by
  have hat : (fun j => ((apChoice a d idx w hw v.resPrime).α j : ℂ)) =
      ![-((idx v.resPrime.val : ℕ):ℂ), 1] := by
    funext j
    fin_cases j <;> simp [apChoice, h2, apFlag, Spectral.Flag.α]
  simp only [apInput_S]
  exact (apXi_fee_tendsto (by positivity) (apEnergy_nat_pos ha hd hn)
    (apChoice a d idx w hw v.resPrime) (idx v.resPrime.val) (by simpa using hat)).comp
    (apScale_tendsto hn)

#print axioms apL_map
#print axioms apInput_j_tendsto
#print axioms apInput_S_tendsto
end JSP546.Sharp

/-! Pass the Lean spectral inequality to the limit for the arithmetic-progression flags. -/
noncomputable section
namespace JSP546.Sharp
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open OAI.NumberTheory.Transcendence.Arith NumberField
open scoped Matrix Topology BigOperators
open Matrix Filter Weighted

variable {K : Type} [Field K] [NumberField K]

variable {a d n : ℕ} (ha : 0 < a) (hd : 0 < d) (hc : a.Coprime d)
  (hn : 0 < n) (B : Band) (idx : ℕ → ℕ) (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p)
  (hs : Stable B (fun v : FinPlace K => apChoice a d idx w hw v.resPrime))
  (hf : {v : FinPlace K | ¬(apChoice a d idx w hw v.resPrime).Null}.Finite)

local notation "P" => apInput ha hd hc hn B idx w hw hs hf
local notation "E" => apEnergy a d ((n:ℝ)/4)
local notation "N" => fun k : ℕ => (((k+1)*4*n:ℕ):ℝ)
theorem apInput_delta (k : ℕ) : Total (P k).δ (Real.log (N k)) := by
  let N' := (k+1)*4*n
  have hN : (N':K) ≠ 0 := by exact_mod_cast (show N' ≠ 0 by unfold N'; positivity)
  have hu : (fun i => ((P k).x i : K)) = (N':K) • ![(a:K),(d:K)] := by
    funext i
    fin_cases i <;> simp [apInput,N',map_ofNat]
  have he := (total_log (N':K)).neg
  have hj : (𝔼 σ : K →+* ℂ, Real.log ‖σ (N':K)‖) = Real.log (N k) := by
    change _ = Real.log (N' : ℝ)
    simp [Finset.expect_const Finset.univ_nonempty]
  rw [neg_neg, hj] at he
  refine he.congr fun v => ?_
  rw [Input.δ,hu,delta_smul v (a := (N':K)) _ hN, ap_delta_zero v hc, add_zero]
  intro e
  have h0 := congrFun e 0
  exact ((Nat.cast_ne_zero (R := K)).mpr ha.ne') h0

def apTerm (a d n : ℕ) (B : Band) (idx : ℕ → ℕ) (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p)
    (p : Nat.Primes) : ℝ :=
  let f := apChoice a d idx w hw p
  f.psi B - f.w * (Real.log (apNorm ((n:ℝ)/4) (idx p.val)) / 2)

include ha hd hc hn hs hf in
theorem apInput_limit [IsGalois ℚ K] [IsTotallyComplex K] :
    wsum (fun v : FinPlace K => apTerm a d n B idx w hw v.resPrime) ≤
      B.width * (Real.log E + 2 * B.len + 4 * theta B) := by
  classical
  let F := fun v : FinPlace K => apChoice a d idx w hw v.resPrime
  let S₀ := fun v : FinPlace K => Real.log (apNorm ((n:ℝ)/4) (idx v.resPrime.val)) / 2
  let g (k : ℕ) (v : FinPlace K) := (F v).psi B - (F v).w * (P k).S v
  let h (k : ℕ) := B.width * ((P k).j - 2*Real.log (N k) + 2 * B.len + 4 * theta B)
  have hub (k : ℕ) : wsum (g k) ≤ h k := by
    have hg : Function.HasFiniteSupport (g k) := by
      refine hf.subset fun v hv hnull => hv ?_
      have h₀ : (F v).Null := hnull
      simp only [g, h₀.psi_eq_zero B, h₀.1, zero_mul, sub_zero]
    have ht := (total_wsum hg).add ((apInput_delta ha hd hc hn B idx w hw hs hf k).mul
      (2 * B.width))
    have ht' : Total (fun v => ((P k).flag v).psi (P k).band +
        2 * (P k).band.width * (P k).δ v - ((P k).flag v).w * (P k).S v)
        (wsum (g k) + 2 * B.width * Real.log (N k)) := by
      refine ht.congr fun v => ?_
      change (F v).psi B - (F v).w * (P k).S v + 2*B.width*(P k).δ v =
        (F v).psi B + 2*B.width*(P k).δ v - (F v).w * (P k).S v
      ring
    have hx := ht'.eq.ge.trans (inequality (P k))
    change _ ≤ B.width * ((P k).j + 2 * B.len + 4 * theta B) at hx
    unfold h
    linarith
  have hl : Tendsto (fun k => wsum (g k)) atTop
      (𝓝 (wsum (fun v : FinPlace K => apTerm a d n B idx w hw v.resPrime))) := by
    refine tendsto_wsum (g := g) ?_ ?_
    · intro v
      by_cases h2 : 2 ≤ (a + idx v.resPrime.val * d).factorization v.resPrime.val
      · change Tendsto (fun k => (F v).psi B - (F v).w * (P k).S v) atTop
          (𝓝 ((F v).psi B - (F v).w * S₀ v))
        exact tendsto_const_nhds.sub ((apInput_S_tendsto ha hd hc hn B idx w hw hs hf v h2).const_mul _ )
      · have he : (F v).w = 0 := by unfold F apChoice; rw [ite_eq_right h2]; rfl
        change Tendsto (fun k => (F v).psi B - (F v).w * (P k).S v) atTop
          (𝓝 ((F v).psi B - (F v).w * S₀ v))
        simp only [he,zero_mul,sub_zero]
        exact tendsto_const_nhds
    · have hco : ∀ᶠ v : FinPlace K in cofinite, (F v).Null := eventually_cofinite.mpr hf
      filter_upwards [hco] with v hv
      change (F v).psi B - (F v).w * S₀ v = 0 ∧ ∀ k, g k v = 0
      simp only [g, hv.psi_eq_zero B, hv.1, zero_mul, sub_zero, and_self, forall_const]
  have hr : Tendsto h atTop (𝓝 (B.width * (Real.log E + 2 * B.len + 4 * theta B))) :=
    (((apInput_j_tendsto ha hd hc hn B idx w hw hs hf).add_const _).add_const _).const_mul _
  exact le_of_tendsto_of_tendsto' hl hr hub

include ha hd hc hn hs hf in
theorem apInput_prime_limit [IsGalois ℚ K] [IsTotallyComplex K]
    (hfin : Function.HasFiniteSupport (apTerm a d n B idx w hw)) :
    (∑ᶠ p, apTerm a d n B idx w hw p) ≤
      B.width * (Real.log E + 2 * B.len + 4 * theta B) := by
  rw [← (total_resPrime K hfin).eq]
  exact apInput_limit ha hd hc hn B idx w hw hs hf

#print axioms apInput_delta
#print axioms apInput_limit
#print axioms apInput_prime_limit
end JSP546.Sharp
