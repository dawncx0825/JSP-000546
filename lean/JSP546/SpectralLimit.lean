import JSP546.Padding
import OAI.NumberTheory.Beal.Weighted

/-! Pass the Lean spectral inequality to the limit for the arithmetic-progression flags. -/
noncomputable section
namespace JSP546
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open OAI.NumberTheory.Transcendence.Arith NumberField
open scoped Matrix Topology BigOperators
open Matrix Filter Weighted

variable {K : Type} [Field K] [NumberField K]

private theorem padic_unit (v : FinPlace K) {m : ℕ} (hp : ¬ v.resPrime.val ∣ m) :
    v.abv m = 1 := by
  have hm : m ≠ 0 := fun e => hp (e.symm ▸ dvd_zero _)
  have h := VExact.natCast (p := v.resPrime.val) hm
  rw [padicValNat.eq_zero_of_not_dvd hp, Nat.cast_zero] at h
  rw [← v.norm_embedding, map_natCast]
  simpa [VExact] using h

private theorem padic_nat_le_one (v : FinPlace K) (m : ℕ) :
    v.abv m ≤ 1 := by
  rw [← v.norm_embedding, map_natCast]
  simpa [VBound] using (JBound.natCast (p := v.resPrime.val) m).val

theorem ap_delta_zero (v : FinPlace K) {a d : ℕ} (hc : a.Coprime d) :
    delta v ![(a:K),(d:K)] = 0 := by
  have h : max (v.abv a) (v.abv d) = 1 := by
    refine le_antisymm (max_le (padic_nat_le_one v a) (padic_nat_le_one v d)) ?_
    by_cases hp : v.resPrime.val ∣ a
    · have hpd := v.resPrime.property.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hp hc)
      exact le_max_of_le_right (padic_unit v hpd).ge
    · exact le_max_of_le_left (padic_unit v hp).ge
  change -Real.log (max (v.abv a) (v.abv d)) = 0
  rw [h,Real.log_one,neg_zero]

variable {a d n : ℕ} (ha : 0 < a) (hd : 0 < d) (hc : a.Coprime d)
  (hn : 0 < n) (B : Band) (idx : ℕ → ℕ) (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p)
  (hs : Stable B (fun v : FinPlace K => apChoice a d idx w hw v.resPrime))
  (hf : {v : FinPlace K | ¬(apChoice a d idx w hw v.resPrime).Null}.Finite)

local notation "P" => apInput ha hd hc hn B idx w hw hs hf
local notation "E" => apEnergy a d ((n:ℝ)/2)
local notation "N" => fun k : ℕ => (((k+1)*n:ℕ):ℝ)
theorem apInput_delta (k : ℕ) : Total (P k).δ (Real.log (N k)) := by
  let N' := (k+1)*n
  have hN : (N':K) ≠ 0 := by exact_mod_cast (show N' ≠ 0 by unfold N'; positivity)
  have hu : (fun i => ((P k).x i : K)) = (N':K) • ![(a:K),(d:K)] := by
    funext i
    fin_cases i <;> simp [apInput,N']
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
  f.psi B - f.w * (Real.log (apNorm ((n:ℝ)/2) (idx p.val)) / 2)

include ha hd hc hn hs hf in
theorem apInput_limit [IsGalois ℚ K] [IsTotallyComplex K] :
    wsum (fun v : FinPlace K => apTerm a d n B idx w hw v.resPrime) ≤
      B.width * (Real.log E + 2 * B.len + 4 * theta B) := by
  classical
  let F := fun v : FinPlace K => apChoice a d idx w hw v.resPrime
  let S₀ := fun v : FinPlace K => Real.log (apNorm ((n:ℝ)/2) (idx v.resPrime.val)) / 2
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
end JSP546
