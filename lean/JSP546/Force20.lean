import JSP546.Force
namespace JSP546.Force

def extra := [23,29,31,37,41,53,59,71,73,79,89,97,107,113,137,139,149,151,157,191,197,199,233]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8000 in
theorem packet20 : valid extra = true ∧ 2^138 ≤ extra.prod ∧ extra.prod.Coprime 230945 := by
  decide +kernel

theorem height20 {E M x : ℕ} {D : ℤ} (he : 0<E) (hem : E ≤ M)
    (hx : E = 230945*x^2) (h : Profile E D) :
    (190:ℝ) ≤ Real.log M := by
  have aux (ps : List ℕ) (hh : valid ps = true) (hc : ps.prod.Coprime 230945) :
      ps.prod ∣ x := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hh
      simp only [List.prod_cons,Nat.coprime_mul_iff_left] at hc
      have hp : p.Prime := by
        have h1 := hh.1.1
        rw [checks,Bool.and_eq_true,decide_eq_true_eq] at h1
        exact h1.1.1
      have dv := force_dvd h hh.1.1
      rw [hx] at dv
      exact hh.1.2.mul_dvd_of_dvd_of_dvd (hp.dvd_of_dvd_pow (hc.1.dvd_of_dvd_mul_left dv))
        (ih hh.2 hc.2)
  have hpos : 0<x := by by_contra! h0; rw [Nat.eq_zero_of_le_zero h0] at hx; simp at hx; omega
  have hm := packet20.2.1.trans (Nat.le_of_dvd hpos (aux extra packet20.1 packet20.2.2))
  have hm' : 2^276 ≤ M := calc
    2^276 = (2^138)^2 := by rw [← pow_mul]
    _ ≤ x^2 := Nat.pow_le_pow_left hm 2
    _ ≤ M := by omega
  have hh := Real.log_le_log (by norm_num : (0:ℝ)<2^276)
    (show (2:ℝ)^276 ≤ M by exact_mod_cast hm')
  rw [Real.log_pow] at hh
  norm_num at hh
  linarith [Real.log_two_gt_d9]

#print axioms height20
end JSP546.Force
