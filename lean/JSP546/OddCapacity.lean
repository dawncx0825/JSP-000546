import JSP546.OddCapRows
import JSP546.Bertrand
import Mathlib.Data.Nat.GCD.BigOperators

/-! Excluding small heights by bounding the possible prime powers in the product. -/
namespace JSP546
open Nat Finset
namespace OddCap

private theorem fac_eq {n p : ℕ} (hp : p.Prime) (hn : n ≤ 33) :
    (n !).factorization p = Capacity.facOrder n p := by
  have hh : n < p^7 :=
    (show n < 2^7 by omega).trans_le (Nat.pow_le_pow_left hp.two_le _)
  rw [factorization_factorial hp (Nat.log_lt_of_lt_pow' (by decide) hh),
    Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ,Capacity.facOrder]

private theorem tiny {k v e l L : ℕ} (hv : k ≤ l*v) (hb : l*v ≤ e)
    (he : e<L) (hl : L≤l) : k=0 := by
  by_cases h : v=0
  · simp [h] at hv
    exact hv
  have := Nat.mul_le_mul_left l (show 1≤v by omega)
  omega

private theorem bound {a d n y B l L : ℕ} (ha : 0<a) (hc : a.Coprime d)
    (hu : n≤33) (hl : L≤l) (ht : n=14 → L=3 → l=3) (eq : block a d n = y^l)
    (hm : a+n*d ≤ B) (hB : B < 41^L) (b : Bool) (ho : b = true → d = 2) :
    block a d n ≤ cap n L B b := by
  have hpos : 0 < cap n L B b := by
    apply List.prod_pos
    intro v hv
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
    have h0 : p ≠ 0 := by
      rintro rfl
      exact (by decide : (0:ℕ) ∉ primes) hp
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
  have hv := hval
  rw [eq, factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hb hv
  by_cases hbig : 41 ≤ p
  · have hp2 := hB.trans_le (Nat.pow_le_pow_left hbig L)
    have he : peak a d n p < L := by
      by_contra! hh
      exact hp2.not_ge ((Nat.pow_le_pow_right hp.pos hh).trans hpeak)
    rw [factorization_factorial_eq_zero_of_lt (by omega : n < p),add_zero] at hb
    rw [tiny hv hb he hl, pow_zero]
    exact one_dvd _
  have hle : k ≤ exponent n L B b p := by
    have hlog := Nat.le_log_of_pow_le hp.one_lt hpeak
    rw [fac_eq hp hu] at hb
    have ub : l * y.factorization p ≤ Capacity.facOrder n p + Nat.log p B := by omega
    unfold exponent
    dsimp only
    split_ifs with he hs hh
    · simp only [Bool.and_eq_true,beq_iff_eq] at he
      have he' : d=p := (ho he.1).trans he.2.symm
      have hco : d.Coprime (block a d n) := Nat.coprime_prod_right_iff.mpr fun i _ =>
        ((Nat.coprime_add_mul_right_left a d i).mpr hc).symm
      rw [he'] at hco hval
      rw [factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hco)] at hval
      exact hval
    · exact (tiny hv ub hs hl).le
    · rw [ht hh.1 hh.2] at hv ub
      omega
    · exact hv.trans ub
  exact dvd_trans (pow_dvd_pow p hle)
    (List.dvd_prod (List.mem_map.mpr ⟨p,prime_mem ⟨p,by omega⟩ hp,rfl⟩))

private theorem large {a d n y l L : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d)
    (hn : 9≤n) (hu : n≤33) (hL : 3≤L) (hl : L≤l) (ht : n=14 → L=3 → l=3)
    (eq : block a d n = y^l) (hf : first n L) : 3*n < a+n*d := by
  by_contra! h3
  have hn0 : 0 < n := by omega
  have hB : 3*n < 41^L := (show 3*n < 41^3 by omega).trans_le (Nat.pow_le_pow_right (by decide) hL)
  have hd2 : d ≤ 2 := by
    by_contra! h
    have := Nat.mul_le_mul_left n (show 3≤d by omega)
    omega
  rcases (show d=1 ∨ d=2 by omega) with rfl|rfl
  · by_cases hs : a ≤ n+1
    · exact consecutive_small ha hn0 hs (by omega) eq
    have hl' : (n+2)^(n+1) ≤ block a 1 n := by
      rw [block,← Finset.card_range (n+1),← Finset.prod_const]
      simp only [Finset.card_range]
      exact Finset.prod_le_prod fun i _ => by omega
    exact hf.1.not_ge (hl'.trans (bound ha hc hu hl ht eq h3 hB false (by simp)))
  · have hh := bound ha hc hu hl ht eq h3 hB true (fun _ => rfl)
    have hl' : n^n * (n ! * 2^n) ≤ n^n * block a 2 n := by
      refine le_trans ?_ (product_bound ha 2 n)
      rw [mul_left_comm,← mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)
    exact hf.2.not_ge ((Nat.le_of_mul_le_mul_left hl' (pow_pos hn0 n)).trans hh)

private theorem exclude {a d n y l L lo hi : ℕ} (ha : 0<a) (hc : a.Coprime d)
    (hu : n≤33) (hl : L≤l) (ht : n=14 → L=3 → l=3) (eq : block a d n = y^l)
    (h3 : 3*n < a+n*d) (h : test n L lo hi) (hlo : lo ≤ a+n*d)
    (hhi : a+n*d ≤ hi) (hB : hi < 41^L) : False := by
  have hw := bound ha hc hu hl ht eq hhi hB false (by simp)
  have hm := Nat.pow_le_pow_left (show max (3*n+1) lo ≤ a+n*d by omega) n
  exact h.not_ge (((Nat.mul_le_mul_left (factorial n) hm).trans (product_bound ha d n)).trans
    (Nat.mul_le_mul_left _ hw))

end OddCap
open OddCap

theorem odd_capacity {a d n y l : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d)
    (hn : 9≤n) (hu : n≤33) (hl : 3≤l) (eq : block a d n = y^l) :
    (n=9 → 11≤l → 2^49≤a+n*d) ∧ (n=10 → 7≤l → 2^28≤a+n*d) ∧
    (11≤n → n≤14 → 5≤l → 2^24≤a+n*d) ∧ (n=14 → l=3 → 2^16≤a+n*d) ∧
    (15≤n → 2^15≤a+n*d) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro hn1 hl1
    by_contra! hsmall
    have hL : 11 ≤ l := by omega
    have ht : n=14 → 11=3 → l=3 := by omega
    obtain ⟨hf,t0,t1,t2,t3,t4⟩ := checked0 ⟨n,by omega⟩ (by change 9≤n; omega)
    have h3 := large ha hd hc hn hu (by decide) hL ht eq hf
    by_cases hb0 : a+n*d ≤ 2186
    · exact exclude ha hc hu hL ht eq h3 t0 (by omega) (by omega) (by decide)
    by_cases hb1 : a+n*d ≤ 48828124
    · exact exclude ha hc hu hL ht eq h3 t1 (by omega) (by omega) (by decide)
    by_cases hb2 : a+n*d ≤ 1792160394036
    · exact exclude ha hc hu hL ht eq h3 t2 (by omega) (by omega) (by decide)
    by_cases hb3 : a+n*d ≤ 116490258898218
    · exact exclude ha hc hu hL ht eq h3 t3 (by omega) (by omega) (by decide)
    exact exclude ha hc hu hL ht eq h3 t4 (by omega) (by omega) (by decide)
  · intro hn1 hl1
    by_contra! hsmall
    have hL : 7 ≤ l := by omega
    have ht : n=14 → 7=3 → l=3 := by omega
    obtain ⟨hf,t0,t1,t2⟩ := checked1 ⟨n,by omega⟩ (by change 10≤n; omega)
    have h3 := large ha hd hc hn hu (by decide) hL ht eq hf
    by_cases hb0 : a+n*d ≤ 3124
    · exact exclude ha hc hu hL ht eq h3 t0 (by omega) (by omega) (by decide)
    by_cases hb1 : a+n*d ≤ 4194303
    · exact exclude ha hc hu hL ht eq h3 t1 (by omega) (by omega) (by decide)
    exact exclude ha hc hu hL ht eq h3 t2 (by omega) (by omega) (by decide)
  · intro hn1 hn2 hl1
    by_contra! hsmall
    have hL : 5 ≤ l := by omega
    have ht : n=14 → 5=3 → l=3 := by omega
    obtain ⟨hf,t0,t1,t2,t3,t4⟩ := checked2 ⟨n,by omega⟩ (by change 11≤n; omega)
    have h3 := large ha hd hc hn hu (by decide) hL ht eq hf
    by_cases hb0 : a+n*d ≤ 342
    · exact exclude ha hc hu hL ht eq h3 t0 (by omega) (by omega) (by decide)
    by_cases hb1 : a+n*d ≤ 14640
    · exact exclude ha hc hu hL ht eq h3 t1 (by omega) (by omega) (by decide)
    by_cases hb2 : a+n*d ≤ 1419856
    · exact exclude ha hc hu hL ht eq h3 t2 (by omega) (by omega) (by decide)
    by_cases hb3 : a+n*d ≤ 6436342
    · exact exclude ha hc hu hL ht eq h3 t3 (by omega) (by omega) (by decide)
    exact exclude ha hc hu hL ht eq h3 t4 (by omega) (by omega) (by decide)
  · intro hn1 hl1
    by_contra! hsmall
    have hL : 3 ≤ l := by omega
    have ht : n=14 → 3=3 → l=3 := by omega
    obtain ⟨hf,t0,t1,t2,t3⟩ := checked3 ⟨n,by omega⟩ (by change 14≤n; omega)
    have h3 := large ha hd hc hn hu (by decide) hL ht eq hf
    by_cases hb0 : a+n*d ≤ 168
    · exact exclude ha hc hu hL ht eq h3 t0 (by omega) (by omega) (by decide)
    by_cases hb1 : a+n*d ≤ 2400
    · exact exclude ha hc hu hL ht eq h3 t1 (by omega) (by omega) (by decide)
    by_cases hb2 : a+n*d ≤ 24388
    · exact exclude ha hc hu hL ht eq h3 t2 (by omega) (by omega) (by decide)
    exact exclude ha hc hu hL ht eq h3 t3 (by omega) (by omega) (by decide)
  · intro hn1
    by_contra! hsmall
    have hL : 3 ≤ l := by omega
    have ht : n=14 → 3=3 → l=3 := by omega
    obtain ⟨hf,t0,t1,t2,t3,t4,t5⟩ := checked4 ⟨n,by omega⟩ (by change 15≤n; omega)
    have h3 := large ha hd hc hn hu (by decide) hL ht eq hf
    by_cases hb0 : a+n*d ≤ 120
    · exact exclude ha hc hu hL ht eq h3 t0 (by omega) (by omega) (by decide)
    by_cases hb1 : a+n*d ≤ 288
    · exact exclude ha hc hu hL ht eq h3 t1 (by omega) (by omega) (by decide)
    by_cases hb2 : a+n*d ≤ 1330
    · exact exclude ha hc hu hL ht eq h3 t2 (by omega) (by omega) (by decide)
    by_cases hb3 : a+n*d ≤ 12166
    · exact exclude ha hc hu hL ht eq h3 t3 (by omega) (by omega) (by decide)
    by_cases hb4 : a+n*d ≤ 29790
    · exact exclude ha hc hu hL ht eq h3 t4 (by omega) (by omega) (by decide)
    exact exclude ha hc hu hL ht eq h3 t5 (by omega) (by omega) (by decide)

#print axioms odd_capacity
end JSP546
