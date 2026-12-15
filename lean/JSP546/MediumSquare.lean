import JSP546.Mass
import Mathlib.Data.Nat.Sqrt

/-! A projective residue sieve modulo 24 for short square products. -/
open Nat Finset
namespace JSP546.MediumSquare

def options : ℕ → List ℕ
  | 0 => [1, 2, 3, 5, 6, 7, 10, 14, 15, 21, 30, 35, 42, 70, 105, 210]
  | 1 => [1]
  | 2 => [2]
  | 3 => [3, 35]
  | 4 => [1, 7]
  | 5 => [5]
  | 6 => [6, 14, 30, 70]
  | 7 => [7]
  | 8 => [2, 5, 14, 35]
  | 9 => [1, 105]
  | 10 => [10]
  | 11 => [35]
  | 12 => [1, 3, 5, 7, 15, 21, 35, 105]
  | 13 => []
  | 14 => [14]
  | 15 => [7, 15]
  | 16 => [1, 7, 10, 70]
  | 17 => []
  | 18 => [2, 10, 42, 210]
  | 19 => []
  | 20 => [5, 35]
  | 21 => [5, 21]
  | 22 => [70]
  | 23 => []
  | _ => []

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 6000 in
private theorem reduced :
    ∀ c : Fin 211, ∀ x : Fin 24, c.val ∣ 210 →
    c.val ∈ options ((c.val * x.val^2)%24) := by decide +kernel

theorem mem_options {a d i c x : ℕ} (hd : c ∣ 210) (he : a+i*d = c*x^2) :
    c ∈ options ((a%24+i*(d%24))%24) := by
  have hc := Nat.le_of_dvd (by decide : 0 < 210) hd
  have hh := reduced ⟨c,by omega⟩ ⟨x%24,Nat.mod_lt _ (by decide)⟩ hd
  change c ∈ options ((c*(x%24)^2)%24) at hh
  rw [Nat.mod_add_mod, Nat.add_mod, Nat.mul_mod_mod, ← Nat.add_mod, he]
  rw [Nat.mul_mod, Nat.pow_mod, ← Nat.mul_mod]
  exact hh

def reject (a d : ℕ) : Prop :=
  (a%2=0 ∧ d%2=0) ∨ (a%3=0 ∧ d%3=0)

instance (a d : ℕ) : Decidable (reject a d) := by unfold reject; infer_instance

private theorem primitive {a d : ℕ} (hc : a.Coprime d) :
    ¬ reject (a%24) (d%24) := by
  rintro (⟨h1,h2⟩ | ⟨h1,h2⟩)
  · have hdv := Nat.dvd_gcd (show 2 ∣ a from Nat.dvd_iff_mod_eq_zero.mpr (by omega))
      (show 2 ∣ d from Nat.dvd_iff_mod_eq_zero.mpr (by omega))
    rw [hc.gcd_eq_one] at hdv
    exact Nat.prime_two.not_dvd_one hdv
  · have hdv := Nat.dvd_gcd (show 3 ∣ a from Nat.dvd_iff_mod_eq_zero.mpr (by omega))
      (show 3 ∣ d from Nat.dvd_iff_mod_eq_zero.mpr (by omega))
    rw [hc.gcd_eq_one] at hdv
    exact Nat.prime_three.not_dvd_one hdv

def compatible (i v : ℕ) (p : List ℕ) : Bool :=
  (List.range i).all fun j => decide (Nat.gcd v (p[j]?.getD 0) ∣ i-j)

def finish (goal p : List ℕ) : Bool :=
  decide (p.prod.sqrt^2 = p.prod →
    ¬(p[0]?=some 1 ∧ p[1]?=some 1 ∧ p[2]?=some 1 ∧ p[3]?=some 1) →
      p = goal ∨ p = goal.reverse)

def scan (goal : List ℕ) (a d : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, p => finish goal p
  | n+1, i, p =>
    (options ((a+i*d)%24)).all fun v =>
      !compatible i v p || scan goal a d n (i+1) (p++[v])

def check (k : ℕ) (goal : List ℕ) : Bool :=
  (List.range 24).all fun a => (List.range 24).all fun d =>
    decide (reject a d) || scan goal a d k 0 []

private theorem mapped (c : ℕ → ℕ) (k : ℕ) :
    ((List.range k).map c).prod = ∏ i ∈ range k, c i := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.prod_range_succ, Finset.prod_range_succ, ih]

private theorem get_map (c : ℕ → ℕ) {i j : ℕ} (h : j < i) :
    ((List.range i).map c)[j]? = some (c j) := by
  rw [List.getElem?_eq_getElem (by simpa using h)]
  simp

theorem sound {k a d : ℕ} {c x : ℕ → ℕ} {goal : List ℕ}
    (hk : 4 ≤ k) (hc : a.Coprime d)
    (h : ∀ i < k, c i ∣ 210 ∧ a+i*d = c i*(x i)^2)
    (he : ∃ z : ℕ, ∏ i ∈ range k, c i = z^2)
    (hn : ¬(c 0=1 ∧ c 1=1 ∧ c 2=1 ∧ c 3=1))
    (hs : check k goal = true) :
    (List.range k).map c = goal ∨ (List.range k).map c = goal.reverse := by
  have hv (i : ℕ) (hi : i < k) : compatible i (c i) ((List.range i).map c) = true := by
    rw [compatible,List.all_eq_true]
    intro j hj
    have hj' := List.mem_range.mp hj
    rw [decide_eq_true_eq,get_map c hj']
    apply common_dvd_gap hc
    · rw [(h i hi).2]
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
    · rw [(h j (by omega)).2]
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  have hh (n i : ℕ) (hi : i+n = k)
      (hw : scan goal (a%24) (d%24) n i ((List.range i).map c) = true) :
      finish goal ((List.range k).map c) = true := by
    induction n generalizing i with
    | zero => rw [Nat.add_zero] at hi; simpa only [hi, scan] using hw
    | succ n ih =>
      have hi' : i < k := by omega
      rw [scan, List.all_eq_true] at hw
      have ht := hw (c i) (mem_options (h i hi').1 (h i hi').2)
      rw [hv i hi', Bool.not_true, Bool.false_or] at ht
      apply ih (i+1) (by omega)
      simpa only [List.range_succ, List.map_append, List.map_cons, List.map_nil] using ht
  rw [check, List.all_eq_true] at hs
  have h1 := hs (a%24) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [List.all_eq_true] at h1
  have h2 := h1 (d%24) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [Bool.or_eq_true, decide_eq_true_eq] at h2
  have h3 := hh k 0 (by omega) (h2.resolve_left (primitive hc))
  rw [finish,decide_eq_true_eq, mapped] at h3
  apply h3
  · obtain ⟨z,hz⟩ := he
    rw [hz, Nat.sqrt_eq']
  · simpa only [get_map c (by omega : 0 < k), get_map c (by omega : 1 < k),
      get_map c (by omega : 2 < k), get_map c (by omega : 3 < k), Option.some.injEq] using hn

set_option maxHeartbeats 50000000
set_option maxRecDepth 8000
theorem check8 : check 8 [35,1,2,3,1,5,6,7] = true := by decide +kernel
theorem check9 : check 9 [70,1,2,3,1,5,6,7,2] = true := by decide +kernel
theorem check10 : check 10 [70,1,2,3,1,5,6,7,2,1] = true := by decide +kernel

#print axioms sound
#print axioms check8
#print axioms check9
#print axioms check10
end JSP546.MediumSquare
