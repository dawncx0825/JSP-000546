import JSP546.Fits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! The stronger strict signed-mass stability requirement in the Lean spectral API. -/
noncomputable section
namespace JSP546
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open OAI.NumberTheory.Transcendence.Arith NumberField Function
open scoped Matrix
variable {K : Type} [Field K] [NumberField K]

private theorem one_index {z : Fin 2 → K} (hz : z ≠ 0) :
    ∃ i : ℕ, ∀ j : ℕ, -(j:K) * z 1 - z 0 = 0 → j = i := by
  by_cases h : ∃ i : ℕ, -(i:K) * z 1 - z 0 = 0
  · obtain ⟨i, hi⟩ := h
    have hz1 : z 1 ≠ 0 := by
      intro he
      rw [he, mul_zero, zero_sub, neg_eq_zero] at hi
      apply hz
      funext k
      fin_cases k
      · exact hi
      · exact he
    refine ⟨i, fun j hj => ?_⟩
    have he := mul_right_cancel₀ hz1 ((sub_eq_zero.mp hj).trans (sub_eq_zero.mp hi).symm)
    exact Nat.cast_injective (neg_injective he)
  · exact ⟨0, fun j hj => False.elim (h ⟨j,hj⟩)⟩

theorem apChoice_stable {a d : ℕ} (B : Band) (idx : ℕ → ℕ) (w : ℕ → ℝ)
    (hw : ∀ p, 0 ≤ w p) (Q : ℝ)
    (hf : {v : FinPlace K | ¬(apChoice a d idx w hw v.resPrime).Null}.Finite)
    (hW : 2*B.width + 2*Q < ∑ᶠ v : FinPlace K,
      v.place.weight * (apChoice a d idx w hw v.resPrime).w)
    (hQ : ∀ i : ℕ, (∑ᶠ v : FinPlace K, if idx v.resPrime.val = i then
      v.place.weight * (apChoice a d idx w hw v.resPrime).w else 0) ≤ Q) :
    Stable B (fun v : FinPlace K => apChoice a d idx w hw v.resPrime) := by
  classical
  let F := fun v : FinPlace K => apChoice a d idx w hw v.resPrime
  let μ := fun v : FinPlace K => v.place.weight * (F v).w
  let S := hf.toFinset
  have hz0 (v : FinPlace K) (hv : v ∉ S) : (F v).w = 0 := by
    have hn : (F v).Null := by simpa [S,F] using hv
    exact hn.1
  have hμ (v : FinPlace K) (hv : v ∉ S) : μ v = 0 := by
    simp [μ,hz0 v hv]
  have hsum : (∑ᶠ v, μ v) = ∑ v ∈ S, μ v := by
    apply finsum_eq_sum_of_support_subset
    exact fun v hv => by_contra fun h => hv (hμ v h)
  change 2*B.width + 2*Q < ∑ᶠ v, μ v at hW
  rw [hsum] at hW
  refine ⟨(∑ v ∈ S, μ v)/2 - Q, by linarith, ?_⟩
  intro z hz
  obtain ⟨i, hi⟩ := one_index hz
  specialize hQ i
  change (∑ᶠ v : FinPlace K, if idx v.resPrime.val = i then μ v else 0) ≤ Q at hQ
  rw [finsum_eq_sum_of_support_subset _ (s := S) (by
    intro v hv
    by_contra h
    exact hv (by simp [hμ v h]))] at hQ
  rw [finsum_eq_sum_of_support_subset _ (s := S) (by
    intro v hv
    by_contra h
    have e : (apChoice a d idx w hw v.resPrime).w = 0 := hz0 v h
    exact hv (by simp [e]))]
  refine le_trans (sub_le_sub_left hQ _) ?_
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro v _
  have hp := (F v).w_nonneg
  have hpos : 0 ≤ μ v := mul_nonneg v.place.weight_pos.le hp
  change μ v/2 - (if idx v.resPrime.val = i then μ v else 0) ≤
    v.place.weight * (if (F v).cross z = 0 then -(F v).w/2 else (F v).w/2)
  by_cases hx : (F v).w = 0
  · simp [μ,hx]
  have halign (he : (F v).cross z = 0) : idx v.resPrime.val = i := by
    apply hi
    unfold F apChoice at he hx
    split at he
    · simpa [apFlag, Spectral.Flag.cross, Spectral.Flag.α] using he
    · rename_i h
      rw [if_neg h] at hx
      exact False.elim (hx rfl)
  by_cases he : (F v).cross z = 0
  · rw [if_pos he, if_pos (halign he)]
    unfold μ
    exact le_of_eq (by ring)
  · rw [if_neg he, ← mul_div_assoc]
    change _ ≤ μ v/2
    exact sub_le_self _ (by split <;> linarith)

#print axioms apChoice_stable
end JSP546
