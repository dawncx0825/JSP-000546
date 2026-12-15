import JSP546.Xi
import JSP546.Fits

/-! Integral padding and the arithmetic-progression spectral inputs. -/
noncomputable section
namespace JSP546
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open OAI.NumberTheory.Transcendence.Arith NumberField
open scoped Matrix Topology
open Matrix Filter

variable (K : Type) [Field K] [NumberField K]

def apL (a d n h : ℕ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) (𝓞 K) :=
  fun k => Sum.elim
    (fun j : Fin 2 => !![((h*n*a:ℕ) : 𝓞 K), ((h*n*d:ℕ) : 𝓞 K);
      -((h*n*(a+n*d):ℕ) : 𝓞 K), ((2*h*a+h*n*d:ℕ) : 𝓞 K)] j)
    (fun _ => 0) k

variable {K}

theorem apL_map (a d n h : ℕ) (hn : 0 < n) (σ : K →+* ℂ) :
    (apL K a d n h).map (fun x => σ x) =
      apRows a d ((n:ℝ)/2) ((h*n:ℕ):ℝ) := by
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
  x := ![(((k+1)*n*a:ℕ):𝓞 K), (((k+1)*n*d:ℕ):𝓞 K)]
  x_ne_zero := by
    intro he
    have h0 := congrFun he 0
    have hx : ((k+1)*n*a:ℕ) ≠ 0 := by positivity
    exact (Nat.cast_ne_zero (R := 𝓞 K) |>.mpr hx) h0
  flag := fun v => apChoice a d idx w hw v.resPrime
  fits := fun v => apChoice_fits_integral v ha hd hc idx w hw (N := (k+1)*n) (by positivity)
  stable := hs
  finite := hf
  m := 2
  L := apL K a d n (k+1)
  slot := fun _ => .inl 0
  slot_eq := by intro τ i; fin_cases i <;> simp [apL]
  Ldummy := by intro i j; rfl


local notation "P" => apInput ha hd hc hn B idx w hw hs hf
local notation "E" => apEnergy a d ((n:ℝ)/2)
local notation "N" => fun k : ℕ => (((k+1)*n:ℕ):ℝ)

theorem apInput_Xi (k : ℕ) (σ : K →+* ℂ) :
    (P k).Xi σ = apXi ((n:ℝ)/2) E (N k) := by
  change 1 + ((apL K a d n (k+1)).map (fun x => σ x))ᴴ *
    ((apL K a d n (k+1)).map (fun x => σ x)) = _
  rw [apL_map _ _ _ _ hn]
  exact apRows_gram _ _ _ _ (by positivity)

theorem apInput_j (k : ℕ) :
    (P k).j = Real.log ‖(apXi ((n:ℝ)/2) E (N k)).det‖ / 2 := by
  unfold Input.j
  simp only [apInput_Xi, Finset.expect_const Finset.univ_nonempty]

theorem apInput_S (k : ℕ) (v : FinPlace K) :
    (P k).S v = (apChoice a d idx w hw v.resPrime).fee (apXi ((n:ℝ)/2) E (N k)) := by
  unfold Input.S
  simp only [apInput_Xi, Finset.expect_const Finset.univ_nonempty]
  rfl

include hn in
theorem apScale_tendsto : Tendsto N atTop atTop := by
  refine tendsto_natCast_atTop_atTop.comp ?_
  exact tendsto_atTop_mono (f := fun m : ℕ => m)
    (fun k => le_trans (Nat.le_succ k) (Nat.le_mul_of_pos_right _ hn)) tendsto_id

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
      (𝓝 (Real.log (apNorm ((n:ℝ)/2) (idx v.resPrime.val)) / 2)) := by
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
end JSP546
