import JSP546.BridgeMass
import JSP546.Savings
import JSP546.Integral
import JSP546.SpectralLimit

noncomputable section
namespace JSP546
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open Finset Real

def gain (a d n : ℕ) (B : Band) (p : ℕ) :=
  if hp : p.Prime then
    apTerm a d n B (idx a d n) (primeWeight a d n) (primeWeight_nonneg a d n) ⟨p,hp⟩
  else 0

theorem gain_eq (a d n : ℕ) (B : Band) (p : Nat.Primes) :
    apTerm a d n B (idx a d n) (primeWeight a d n) (primeWeight_nonneg a d n) p =
      gain a d n B p.val := by
  cases p with
  | mk p hp => simp only [gain, dite_eq_left hp]

theorem gain_lower {a d n p : ℕ} {B : Band} (hn : 0 < n) (hlo : B.lo = 1)
    (hhi : B.hi = 4*√(n:ℝ)) (hp : p ∈ active a d n) :
    score (peak a d n p) * log p/√(n:ℝ) +
      0.433*(u n (idx a d n p) * load a d n p)/√(n:ℝ) ≤ gain a d n B p := by
  have hpr := (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1
  have hm := (mem_filter.mp hp).2
  let F := apChoice a d (idx a d n) (primeWeight a d n)
    (primeWeight_nonneg a d n) ⟨p,hpr⟩
  have hF : F = apFlag (idx a d n p) (peak a d n p) p (primeWeight a d n p)
      (primeWeight_nonneg a d n p) hpr := by
    simp only [F, apChoice, ← idx_peak, hm, ite_true]
  have hw : F.w = primeWeight a d n p := by rw [hF]; rfl
  have h1 : score (peak a d n p) * log p/√(n:ℝ) ≤ F.psi B - F.w * log (√(n:ℝ)) :=
    psi_lower (m := (peak a d n p:ℝ)) hlo hhi (by exact_mod_cast hm)
      (Real.log_pos (by exact_mod_cast hpr.one_lt)) (Real.one_le_sqrt.mpr (by exact_mod_cast hn))
      hw (by rw [hF]; rfl) (by rw [hF]; rfl)
  have h2 := mul_le_mul (primeWeight_lower hp) (u_fee hn (idx a d n p))
    (u_nonneg hn (idx_le a d n p)) (primeWeight_nonneg a d n p)
  rw [← hw] at h2
  rw [gain, dite_eq_left hpr]
  change _ ≤ F.psi B - F.w * (log (apNorm ((n:ℝ)/2) (idx a d n p)) / 2)
  rw [show 0.433*(u n (idx a d n p) * load a d n p)/√(n:ℝ) =
    0.433 * load a d n p / √(n:ℝ) * u n (idx a d n p) by ring]
  linarith only [h1,h2]

lemma savings_identity {n H c A : ℝ} (hn : 0 < n) :
    (c+0.433/4)/√n*A - 0.433*√n*H*(1/12+1/(4*n)+1/(6*n^2)) =
      c*A/√n + 0.433*(H*((n^2-1)/(6*n))-((n+1)*H-A)/4)/√n := by
  have hs := Real.sqrt_pos.mpr hn
  field_simp
  ring_nf
  rw [Real.sq_sqrt hn.le]
  ring

theorem gain_total {a d n y l : ℕ} {B : Band} {j c : ℝ}
    (ha : 0 < a) (hc : a.Coprime d) (eq : block a d n = y^l)
    (hlo : B.lo = 1) (hhi : B.hi = 4*√(n:ℝ))
    (hcase : (j = 3 ∧ c = 0.44 ∧ 34 ≤ n ∧ 3 ≤ l) ∨ (j = 2 ∧ c = 0.366 ∧ 100 ≤ n ∧ 2 ≤ l))
    (hH : j * log (2*(n:ℝ)) ≤ log (a+n*d : ℕ)) :
    2*(1-1/(4*√(n:ℝ)))*(log (a+n*d : ℕ)-0.47) ≤
      ∑ p ∈ active a d n, gain a d n B p := by
  have hn : 0 < n := by rcases hcase with h|h <;> omega
  have hl : 2 ≤ l := by rcases hcase with h|h <;> omega
  have hm := active_mass ha hc hn eq hl
  have hsc := active_score (c:=c) ha hc hn eq
    (hcase.imp (fun h => ⟨h.2.1,h.2.2.2⟩) (fun h => ⟨h.2.1,h.2.2.2⟩))
  have hs := savings (d:=d) ha hn
  have hg := sum_le_sum (s := active a d n) (fun _ hp => gain_lower hn hlo hhi hp)
  simp only [sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul, ← mul_sum] at hg
  refine (bridgeComparisonRaw n _ j c (hcase.imp (fun h => ⟨h.1,h.2.1,h.2.2.1⟩)
    (fun h => ⟨h.1,h.2.1,h.2.2.1⟩)) hH).trans ?_
  rw [savings_identity (Nat.cast_pos.mpr hn)]
  apply le_trans _ hg
  simp only [← div_eq_mul_inv]
  apply add_le_add (div_le_div_of_nonneg_right hsc (sqrt_nonneg _))
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  linarith only [hm,hs]

#print axioms gain_total
end JSP546
