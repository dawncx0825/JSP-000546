import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Lattice.Fold

/-! Maximal valuations in primitive progressions. -/
open Finset Nat
namespace JSP546

def peak (a d n p : ℕ) : ℕ :=
  (range (n+1)).sup fun i => (a+i*d).factorization p

theorem peak_witness (a d n p : ℕ) :
    ∃ i ≤ n, peak a d n p = (a+i*d).factorization p := by
  obtain ⟨i, hi, e⟩ := exists_mem_eq_sup (range (n+1)) (nonempty_range_iff.mpr (by omega))
    (fun i => (a+i*d).factorization p)
  exact ⟨i, Nat.le_of_lt_succ (mem_range.mp hi), e⟩

theorem valuation_le_peak {a d n p i : ℕ} (hi : i ≤ n) :
    (a+i*d).factorization p ≤ peak a d n p :=
  le_sup (f := fun j => (a+j*d).factorization p) (mem_range.mpr (by omega : i < n+1))

theorem common_dvd_gap {a d i j r : ℕ} (h : a.Coprime d)
    (hi : r ∣ a+i*d) (hj : r ∣ a+j*d) : r ∣ i-j := by
  have hc := Nat.Coprime.of_dvd_left hi ((Nat.coprime_add_mul_right_left a d i).mpr h)
  apply hc.dvd_of_dvd_mul_right
  simpa only [Nat.add_sub_add_left, Nat.sub_mul] using Nat.dvd_sub hi hj

private theorem fac_sum (p n : ℕ) :
    ∑ i ∈ range n, (i+1).factorization p = (factorial n).factorization p := by
  rw [← Nat.factorization_prod_apply (g := fun i : ℕ => i+1)
    (fun _ _ => Nat.succ_ne_zero _), prod_range_add_one_eq_factorial]

theorem product_factorization_le {a d n p : ℕ} (ha : 0 < a) (h : a.Coprime d)
    (hp : p.Prime) :
    (∏ i ∈ range (n+1), (a+i*d)).factorization p ≤
      peak a d n p + (factorial n).factorization p := by
  obtain ⟨i,hi,he⟩ := peak_witness a d n p
  let v := fun j : ℕ => (a+j*d).factorization p
  have gap (j : ℕ) (hj : j ≤ n) :
      p ^ v j ∣ j-i ∧ p ^ v j ∣ i-j := by
    have dj : p ^ v j ∣ a+j*d :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
    have di : p ^ v j ∣ a+i*d :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mpr
        (he ▸ valuation_le_peak (a := a) (d := d) (p := p) hj)
    exact ⟨common_dvd_gap h dj di, common_dvd_gap h di dj⟩
  have left : ∑ j ∈ range i, v j ≤ (factorial i).factorization p := by
    rw [← sum_range_reflect v, ← fac_sum]
    refine sum_le_sum fun j hj => ?_
    have hj' := mem_range.mp hj
    apply (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero j)).mp
    have h1 := (gap (i-1-j) (by omega)).2
    rwa [show i-(i-1-j) = j+1 by omega] at h1
  have right : ∑ j ∈ range (n-i), v (i+(j+1)) ≤ (factorial (n-i)).factorization p := by
    rw [← fac_sum]
    refine sum_le_sum fun j hj => ?_
    have hj' := mem_range.mp hj
    apply (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero j)).mp
    simpa using (gap (i+(j+1)) (by omega)).1
  have fac := (Nat.factorization_le_iff_dvd
    (mul_ne_zero (factorial_pos i).ne' (factorial_pos (n-i)).ne')
    (factorial_pos n).ne').mpr (factorial_mul_factorial_dvd_factorial hi) p
  rw [Nat.factorization_mul (factorial_pos i).ne' (factorial_pos (n-i)).ne',
    Finsupp.add_apply] at fac
  rw [Nat.factorization_prod_apply (fun j _ => by omega)]
  change ∑ j ∈ range (n+1), v j ≤ _
  rw [show n+1 = i+((n-i)+1) by omega, sum_range_add, sum_range_succ', Nat.add_zero]
  change peak a d n p = v i at he
  omega

#print axioms product_factorization_le
end JSP546
