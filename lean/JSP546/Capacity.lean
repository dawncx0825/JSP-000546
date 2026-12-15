import JSP546.CapacityRows
import JSP546.Bertrand
import Mathlib.Data.Nat.GCD.BigOperators

/-! An even valuation bound rules out all small endpoints in the middle range. -/
namespace JSP546
open Nat Finset
namespace Capacity

private theorem fac_eq {n p : ℕ} (hp : p.Prime) (hn : n ≤ 99) :
    (n !).factorization p = facOrder n p := by
  have hh : n < p^7 :=
    (show n < 2^7 by omega).trans_le (Nat.pow_le_pow_left hp.two_le _)
  rw [factorization_factorial hp (Nat.log_lt_of_lt_pow' (by decide) hh),
    Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ,facOrder]

private theorem bound {a d n y B : ℕ} (ha : 0<a) (hc : a.Coprime d)
    (hu : n≤99) (eq : block a d n = y^2)
    (hm : a+n*d ≤ B) (hB : B ≤ 10500) (b : Bool) (ho : b = true → d = 2) :
    block a d n ≤ cap n B b := by
  have hpos : 0 < cap n B b := by
    apply List.prod_pos
    intro v hv
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
    have h0 : p ≠ 0 := by
      rintro rfl
      exact (by decide : (0:ℕ) ∉ smallPrimes) hp
    exact pow_pos (Nat.pos_of_ne_zero h0) _
  refine Nat.le_of_dvd hpos ((Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr ?_)
  intro p k hp hk
  have hval := (hp.pow_dvd_iff_le_factorization (block_pos ha d n).ne').mp hk
  have hb := product_factorization_le (n:=n) ha hc hp
  change (block a d n).factorization p ≤ _ at hb
  have hpeak : p ^ peak a d n p ≤ B := by
    obtain ⟨i,hi,he⟩ := peak_witness a d n p
    rw [he]
    have hi' : 0 < a+i*d := by omega
    exact (Nat.le_of_dvd hi' ((hp.pow_dvd_iff_le_factorization hi'.ne').mpr le_rfl)).trans
      ((Nat.add_le_add_left (Nat.mul_le_mul_right d hi) a).trans hm)
  by_cases hbig : 103 ≤ p
  · have hp2 : B < p^2 :=
      (show B < 103^2 by omega).trans_le (Nat.pow_le_pow_left hbig _)
    have he : peak a d n p < 2 := by
      by_contra! ht
      exact hp2.not_ge ((Nat.pow_le_pow_right hp.pos ht).trans hpeak)
    rw [factorization_factorial_eq_zero_of_lt (by omega : n < p),
      eq, factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hb
    rw [eq, factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hval
    rw [show k = 0 by omega, pow_zero]
    exact one_dvd _
  have hle : k ≤ exponent n B b p := by
    rw [exponent]
    split_ifs with he
    · simp only [Bool.and_eq_true,beq_iff_eq] at he
      have he' : d=p := (ho he.1).trans he.2.symm
      have hco : d.Coprime (block a d n) := Nat.coprime_prod_right_iff.mpr fun i _ =>
        ((Nat.coprime_add_mul_right_left a d i).mpr hc).symm
      rw [he'] at hco hval
      rw [factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hco)] at hval
      exact hval
    · have hlog := Nat.le_log_of_pow_le hp.one_lt hpeak
      rw [fac_eq hp hu,eq,factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hb
      rw [eq,factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hval
      omega
  exact dvd_trans (pow_dvd_pow p hle)
    (List.dvd_prod (List.mem_map.mpr ⟨p,prime_mem ⟨p,by omega⟩ hp,rfl⟩))

theorem lower {a d n y : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d)
    (hn : 34≤n) (hu : n≤99) (eq : block a d n = y^2) : 10500 < a+n*d := by
  by_contra! hsmall
  have hn0 : 0 < n := by omega
  obtain ⟨h1,h2,t0,t1,t2,t3,t4,t5,t6⟩ := checked ⟨n,by omega⟩ hn
  by_cases h3 : a+n*d ≤ 3*n
  · have hd2 : d ≤ 2 := by
      by_contra! h
      have := Nat.mul_le_mul_left n (show 3≤d by omega)
      omega
    rcases (show d=1 ∨ d=2 by omega) with rfl|rfl
    · by_cases hs : a ≤ n+1
      · exact consecutive_small ha hn0 hs (by decide) eq
      have hl : (n+2)^(n+1) ≤ block a 1 n := by
        rw [block,← Finset.card_range (n+1),← Finset.prod_const]
        simp only [Finset.card_range]
        exact Finset.prod_le_prod fun i _ => by omega
      exact h1.not_ge (hl.trans (bound ha hc hu eq h3 (by omega) false (by simp)))
    · have hh := bound ha hc hu eq h3 (by omega) true (fun _ => rfl)
      have hl : n^n * (n ! * 2^n) ≤ n^n * block a 2 n := by
        refine le_trans ?_ (product_bound ha 2 n)
        rw [mul_left_comm,← mul_pow]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)
      exact h2.not_ge ((Nat.le_of_mul_le_mul_left hl (pow_pos hn0 n)).trans hh)
  have htest {lo hi : ℕ} (h : test n lo hi) (hl : lo ≤ a+n*d)
      (hh : a+n*d ≤ hi) (ht : hi ≤ 10500) : False := by
    have hw := bound ha hc hu eq hh ht false (by simp)
    have hm := Nat.pow_le_pow_left (show max (3*n+1) lo ≤ a+n*d by omega) n
    exact h.not_ge (((Nat.mul_le_mul_left (factorial n) hm).trans (product_bound ha d n)).trans
      (Nat.mul_le_mul_left _ hw))
  by_cases h : a+n*d ≤ 242
  · exact htest t0 (by omega) h (by decide)
  by_cases h' : a+n*d ≤ 840
  · exact htest t1 (by omega) h' (by decide)
  by_cases h'' : a+n*d ≤ 3720
  · exact htest t2 (by omega) h'' (by decide)
  by_cases h4 : a+n*d ≤ 6888
  · exact htest t3 (by omega) h4 (by decide)
  by_cases h5 : a+n*d ≤ 9408
  · exact htest t4 (by omega) h5 (by decide)
  by_cases h6 : a+n*d ≤ 10200
  · exact htest t5 (by omega) h6 (by decide)
  exact htest t6 (by omega) hsmall (by decide)

end Capacity

theorem capacity_lower {a d n y : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d)
    (hn : 34≤n) (hu : n≤99) (eq : block a d n = y^2) : 10500 < a+n*d :=
  Capacity.lower ha hd hc hn hu eq

#print axioms capacity_lower
end JSP546
