import JSP546.HighAllowed
import JSP546.HighDistance
import Mathlib.Tactic.IntervalCases
namespace JSP546.High
open Finset
private theorem cop_line {q : ℕ} (hq : q.Prime) (h : 7<q) (k l r s t v i : ℕ) :
    ¬ q ∣ line k l r s t v i := by
  have aux (p m : ℕ) (hp : 0<p) (hu : p≤7) : ¬ q ∣ p^m :=
    fun e => (not_le.mpr (by omega : p<q)) (Nat.le_of_dvd hp (hq.dvd_of_dvd_pow e))
  unfold line
  simp only [hq.dvd_mul]
  intro he
  rcases he with ((h|h)|h)|h
  · exact aux _ _ (by decide) (by decide) h
  · exact aux _ _ (by decide) (by decide) h
  · exact aux _ _ (by decide) (by decide) h
  · split at h
    · exact aux _ _ (by decide) (by decide) h
    · exact hq.not_dvd_one h

theorem eliminate {a d y k l : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d)
    (hl : 6≤k) (hu : k≤11) (hl5 : 5≤l) (hp : l.Prime) (hl31 : l≤31)
    (hm : a+(k-1)*d < if l=5 then 2^129 else 2^86)
    (eq : ∏ i ∈ range k, (a+i*d) = y^l) (htest : check k l = true) : False := by
  have hb : block a d (k-1) = y^l := by
    unfold block
    rwa [Nat.sub_add_cancel (by omega : 1≤k)]
  obtain ⟨J,x,hJ,hx⟩ := peak_coeffs ha hd hc (by omega) hb
  let v := if 7<k then J 7 else 0
  let c := line k l (J 2) (J 3) (J 5) v
  have hh : ∀ i < k, a+i*d=c i*(x i)^l := by
    intro i hi
    have h := hx i (by omega)
    rw [Nat.sub_add_cancel (by omega : 1≤k)] at h
    unfold c line v
    by_cases h7 : 7<k
    · have hp : ((range k).filter Nat.Prime) = {2,3,5,7} := by interval_cases k <;> decide
      rw [hp] at h
      simp only [prod_insert (by decide : (2:ℕ) ∉ ({3,5,7}:Finset ℕ)),
        prod_insert (by decide : (3:ℕ) ∉ ({5,7}:Finset ℕ)),
        prod_insert (by decide : (5:ℕ) ∉ ({7}:Finset ℕ)),prod_singleton] at h
      simpa only [h7,ite_true,mul_assoc] using h
    · have hle : k ≤ 7 := by omega
      have hp : ((range k).filter Nat.Prime) = {2,3,5} := by interval_cases k <;> decide
      rw [hp] at h
      simp only [prod_insert (by decide : (2:ℕ) ∉ ({3,5}:Finset ℕ)),
        prod_insert (by decide : (3:ℕ) ∉ ({5}:Finset ℕ)),prod_singleton] at h
      simpa only [h7,ite_false,mul_one,mul_assoc] using h
  rw [check,Bool.and_eq_true] at htest
  obtain ⟨hqc,h⟩ := htest
  have hj (p : ℕ) : J p ∈ List.range (k+1) := List.mem_range.mpr (by have := hJ p; omega)
  have hv : v ∈ List.range (if 7<k then k+1 else 1) := by
    unfold v
    split
    · exact hj 7
    · decide
  rw [List.all_eq_true] at h
  have h2 := h _ (hj 2)
  rw [List.all_eq_true] at h2
  have h3 := h2 _ (hj 3)
  rw [List.all_eq_true] at h3
  have h5 := h3 _ (hj 5)
  rw [List.all_eq_true] at h5
  have hv' := h5 _ hv
  have he : ((primes k l).all fun q => allowed k l q c) = true := by
    rw [List.all_eq_true] at hqc ⊢
    intro q hq
    have H := hqc _ hq
    simp only [Bool.and_eq_true,decide_eq_true_eq] at H
    obtain ⟨⟨hp,hd,h7,hk⟩,ht⟩ := H
    exact allowed_of hc hp (by omega) hd (by omega) hk hh
      (fun i _ => cop_line hp h7 _ _ _ _ _ _ i) ht
  change (!((primes k l).all fun q => allowed k l q c) || shape k c) = true at hv'
  rw [he,Bool.not_true,Bool.false_or,shape,List.any_eq_true] at hv'
  obtain ⟨j,hj',hjc⟩ := hv'
  rw [List.mem_range] at hj'
  rw [List.all_eq_true] at hjc
  apply high_distance (j:=j) ha hd hc hl5 hp hl31 (by omega) (by omega) hm hb (by omega)
  intro i hi hne
  refine ⟨x i,?_⟩
  have he' := hjc i (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,beq_iff_eq] at he'
  rw [Nat.sub_add_cancel (by omega : 1≤k),← he'.resolve_left hne]
  exact hh i (by omega)
#print axioms eliminate
end JSP546.High
