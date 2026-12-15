import JSP546.Active
import JSP546.Stable
import JSP546.SpectralLimit
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings

/-! Collect the finite places over the active rational primes. -/
noncomputable section
namespace JSP546
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open OAI.NumberTheory.Transcendence.Arith NumberField Weighted

variable (K : Type) [Field K] [NumberField K] {a : ℕ} (d n : ℕ)

variable {d n} in
theorem wsum_active (f : Nat.Primes → ℝ) (g : ℕ → ℝ)
    (hf : ∀ p, f p = if p.val ∈ active a d n then g p.val else 0) :
    wsum (fun v : FinPlace K => f v.resPrime) = ∑ p ∈ active a d n, g p := by
  classical
  let S : Finset Nat.Primes := (active a d n).subtype Nat.Prime
  have hmem (p : Nat.Primes) : p ∈ S ↔ p.val ∈ active a d n :=
    Finset.mem_subtype
  have hs : Function.support f ⊆ (S : Set Nat.Primes) := by
    intro p hp
    apply (hmem p).mpr
    exact by_contra fun h => hp ((hf p).trans (ite_eq_right h))
  rw [(total_resPrime K (S.finite_toSet.subset hs)).eq,
    finsum_eq_sum_of_support_subset f hs]
  apply Finset.sum_bij (fun p _ => p.val)
  · exact fun p hp => (hmem p).mp hp
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro p hp
    have hpr : p.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
    exact ⟨⟨p,hpr⟩,(hmem _).mpr hp,rfl⟩
  · exact fun p hp => (hf p).trans (ite_eq_left ((hmem p).mp hp))

local notation "F" => apChoice a d (idx a d n) (primeWeight a d n) (primeWeight_nonneg a d n)

theorem active_finite (ha : 0 < a) :
    {v : FinPlace K | ¬(F v.resPrime).Null}.Finite := by
  have hs : {v : FinPlace K | v.resPrime.val ∈ active a d n}.Finite :=
    (active a d n).finite_toSet.preimage' fun p _ => FinPlace.finite_resPrime K p
  refine hs.subset ?_
  intro v hv
  apply (mem_active ha).mpr
  rw [idx_peak]
  by_contra h
  apply hv
  rw [apChoice,ite_eq_right h]
  exact apNull_null _ _

private theorem active_weight_eq (ha : 0 < a) (p : Nat.Primes) :
    (F p).w = if p.val ∈ active a d n then primeWeight a d n p.val else 0 := by
  simp only [mem_active ha, idx_peak, apChoice]
  split <;> rfl

theorem active_stable (ha : 0 < a) (B : Band)
    (hW : 2*B.width + 2*(Real.log (a+n*d : ℕ)/(2*Real.sqrt n)) <
      ∑ p ∈ active a d n, primeWeight a d n p) :
    Stable B (fun v : FinPlace K => F v.resPrime) := by
  apply apChoice_stable B _ _ _ (Real.log (a+n*d : ℕ)/(2*Real.sqrt n))
    (active_finite K d n ha)
  · exact hW.trans_eq (wsum_active K (fun p => (F p).w) (primeWeight a d n)
      (active_weight_eq d n ha)).symm
  · intro i
    have hw := weight_per_index ha d n i
    rw [Finset.sum_filter] at hw
    have he := wsum_active K (a := a) (d := d) (n := n)
      (fun p => if idx a d n p.val = i then (F p).w else 0)
      (fun p => if idx a d n p = i then primeWeight a d n p else 0) (by
        intro p
        rw [active_weight_eq d n ha]
        split <;> simp)
    unfold wsum at he
    simpa only [mul_ite, mul_zero] using he.le.trans hw

variable {d n} in
theorem active_spectral_limit (ha : 0 < a) (hd : 0 < d) (hc : a.Coprime d) (hn : 0 < n)
    (B : Band) (hW : 2*B.width + 2*(Real.log (a+n*d : ℕ)/(2*Real.sqrt n)) <
      ∑ p ∈ active a d n, primeWeight a d n p)
    (g : ℕ → ℝ) (hg : ∀ p : Nat.Primes, p.val ∈ active a d n →
      apTerm a d n B (idx a d n) (primeWeight a d n) (primeWeight_nonneg a d n) p = g p.val) :
    (∑ p ∈ active a d n, g p) ≤
      B.width * (Real.log (apEnergy a d ((n:ℝ)/2)) + 2*B.len + 4*theta B) := by
  let L := CyclotomicField 4 ℚ
  have : IsCyclotomicExtension {4} ℚ L := by
    convert! CyclotomicField.isCyclotomicExtension 4 ℚ using 1
  have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {4} ℚ L
  have : IsTotallyComplex L := IsCyclotomicExtension.Rat.isTotallyComplex L
    (show 2 < 4 by decide)
  have h := apInput_limit ha hd hc hn B _ _ _
    (active_stable L d n ha B hW) (active_finite L d n ha)
  refine (wsum_active L (apTerm a d n B (idx a d n) (primeWeight a d n)
    (primeWeight_nonneg a d n)) g ?_).symm.le.trans h
  intro p
  by_cases hp : p.val ∈ active a d n
  · exact (hg p hp).trans (ite_eq_left hp).symm
  rw [ite_eq_right hp]
  have hn' : ¬ 2 ≤ (a + idx a d n p.val*d).factorization p.val := by
    rwa [← idx_peak, ← mem_active ha]
  simp only [apTerm, apChoice, ite_eq_right hn', (apNull_null _ _).psi_eq_zero B,
    (apNull_null _ _).1, zero_mul, sub_zero]

#print axioms wsum_active
#print axioms active_stable
#print axioms active_spectral_limit
end JSP546
