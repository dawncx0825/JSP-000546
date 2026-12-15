import JSP546.OddProof
import JSP546.OddLoss
import JSP546.OddTableSound
import JSP546.OddTables
import JSP546.Isolated
import Mathlib.Algebra.BigOperators.Associated

namespace JSP546.OddSharp
open Finset Real

theorem window {a d n y l m N j : ℕ} {W D : ℕ → ℕ} (ha : 0<a) (hd : 0<d)
    (hc : a.Coprime d) (hl : 3≤l) (eq : block a d n = y^l)
    (hm : m≤n) (hN : n≤N) (hm' : 9≤m) (hj : 12≤j)
    (ht : Cert m N W D (j*log 2)) : a+n*d < 2^j := by
  by_contra! hM
  let A := a+(n-m)*d
  have hA : 0<A := by unfold A; omega
  have he (i : ℕ) : A+i*d = a+(n-m+i)*d := by unfold A; rw [add_mul,add_assoc]
  have hl8 : 8 ≤ (j:ℝ)*log 2 := by
    have hh := mul_le_mul_of_nonneg_right (show (12:ℝ) ≤ j by exact_mod_cast hj)
      (show 0 ≤ log 2 by linarith [log_two_gt_d9])
    linarith [log_two_gt_d9]
  have hH : (j:ℝ)*log 2 ≤ log (A+m*d:ℕ) := by
    rw [he,Nat.sub_add_cancel hm,← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast hM)
  refine exclude hA hd ((Nat.coprime_add_mul_right_left a d _).mpr hc) hm'
    (hm.trans hN) hl8 hH ?_ W D ht
  intro p hp hp'
  obtain ⟨hpp,hdiv,_⟩ := Nat.mem_primeFactors.mp hp
  unfold block at hdiv
  obtain ⟨i,hi,hi'⟩ := (hpp.prime.dvd_finsetProd_iff (fun i => A+i*d)).mp hdiv
  have his := mem_range.mp hi
  apply le_trans hl
  apply le_trans _ (valuation_le_peak (i:=i) (by omega))
  rw [he] at hi' ⊢
  exact isolated_factor ha hc eq (by omega) hpp (by omega) (by omega) hi'

def ceiling (n : ℕ) : ℕ :=
  if n=9 then 49 else if n=10 then 28 else if n=11 then 24 else
  if n=12 then 19 else if n=13 then 18 else if n=14 then 16 else 15

theorem height {a d n y l : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d)
    (hl : 3≤l) (eq : block a d n = y^l) (hn : 9≤n) (hu : n≤33) :
    a+n*d < 2^ceiling n := by
  by_cases h9 : n=9
  · subst n
    exact window ha hd hc hl eq le_rfl le_rfl (by decide) (by decide : 12≤49)
      (certify (by decide) (by decide) table9 loss9)
  by_cases h10 : n=10
  · subst n
    exact window ha hd hc hl eq le_rfl le_rfl (by decide) (by decide : 12≤28)
      (certify (by decide) (by decide) table10 loss10)
  by_cases h11 : n=11
  · subst n
    exact window ha hd hc hl eq le_rfl le_rfl (by decide) (by decide : 12≤24)
      (certify (by decide) (by decide) table11 loss11)
  by_cases h12 : n=12
  · subst n
    exact window ha hd hc hl eq le_rfl le_rfl (by decide) (by decide : 12≤19)
      (certify (by decide) (by decide) table12 loss12)
  by_cases h13 : n=13
  · subst n
    exact window ha hd hc hl eq le_rfl le_rfl (by decide) (by decide : 12≤18)
      (certify (by decide) (by decide) table13 loss13)
  by_cases h14 : n=14
  · subst n
    exact window ha hd hc hl eq le_rfl le_rfl (by decide) (by decide : 12≤16)
      (certify (by decide) (by decide) table14 loss14)
  by_cases h15 : n=15
  · subst n
    exact window ha hd hc hl eq le_rfl le_rfl (by decide) (by decide : 12≤15)
      (certify (by decide) (by decide) table15 loss15)
  by_cases h16 : n=16
  · subst n
    exact window ha hd hc hl eq le_rfl le_rfl (by decide) (by decide : 12≤15)
      (certify (by decide) (by decide) table16 loss16)
  by_cases h17 : n=17
  · subst n
    exact window ha hd hc hl eq le_rfl le_rfl (by decide) (by decide : 12≤15)
      (certify (by decide) (by decide) table17 loss17)
  by_cases h18 : n=18
  · subst n
    exact window ha hd hc hl eq le_rfl le_rfl (by decide) (by decide : 12≤15)
      (certify (by decide) (by decide) table18 loss18)
  rw [show ceiling n = 15 by unfold ceiling; split_ifs <;> omega]
  by_cases h19 : n≤22
  · exact window (m:=19) (N:=22) ha hd hc hl eq (by omega) h19 (by decide) (by decide)
      (certify (by decide) (by decide) table19 loss19)
  exact window (m:=23) (N:=33) ha hd hc hl eq (by omega) hu (by decide) (by decide)
    (certify (by decide) (by decide) table23 loss23)
#print axioms height
end JSP546.OddSharp
