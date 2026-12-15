import JSP546.Mass
import Mathlib.Data.Nat.Sqrt

/-! A mod-eight classification of square products of six and seven terms. -/
open Finset Nat
namespace JSP546.SmallSquare
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000

def options : ℕ → List ℕ
  | 0 => [1,2,3,5,6,10,15,30]
  | 1 => [1]
  | 2 => [2,10]
  | 3 => [3]
  | 4 => [1,3,5,15]
  | 5 => [5]
  | 6 => [6,30]
  | _ => [15]

private theorem reduced :
    ∀ c : Fin 31, ∀ x : Fin 8, c.val ∣ 30 →
    c.val ∈ options ((c.val * x.val^2)%8) := by decide +kernel

theorem mem_options {a d i c x : ℕ} (hd : c ∣ 30) (he : a+i*d = c*x^2) :
    c ∈ options ((a%8+i*(d%8))%8) := by
  have hc := Nat.le_of_dvd (by decide : 0 < 30) hd
  have hh := reduced ⟨c,by omega⟩ ⟨x%8,Nat.mod_lt _ (by decide)⟩ hd
  change c ∈ options ((c*(x%8)^2)%8) at hh
  rw [Nat.mod_add_mod, Nat.add_mod, Nat.mul_mod_mod, ← Nat.add_mod, he]
  rw [Nat.mul_mod, Nat.pow_mod, ← Nat.mul_mod]
  exact hh

def Compatible (k : ℕ) (c : ℕ → ℕ) : Prop :=
  (∀ i < k, ∀ j < k, Nat.gcd (c i) (c j) ∣ i-j) ∧
  (∃ z : ℕ, ∏ i ∈ range k, c i = z^2) ∧ ¬(c 0=1 ∧ c 1=1 ∧ c 2=1 ∧ c 3=1)

theorem compatibility {a d k : ℕ} {c x : ℕ → ℕ} (hc : a.Coprime d)
    (h : ∀ i < k, c i ∣ 30 ∧ a+i*d = c i*(x i)^2)
    (he : ∃ z : ℕ, ∏ i ∈ range k, c i = z^2)
    (hn : ¬(c 0=1 ∧ c 1=1 ∧ c 2=1 ∧ c 3=1)) : Compatible k c := by
  refine ⟨?_,he,hn⟩
  intro i hi j hj
  apply common_dvd_gap hc
  · rw [(h i hi).2]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  · rw [(h j hj).2]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _

private theorem primitive {a d : ℕ} (hc : a.Coprime d) :
    ¬ (a%8%2=0 ∧ d%8%2=0) := by
  rintro ⟨h1,h2⟩
  have hdv := Nat.dvd_gcd (show 2 ∣ a from Nat.dvd_iff_mod_eq_zero.mpr (by omega))
    (show 2 ∣ d from Nat.dvd_iff_mod_eq_zero.mpr (by omega))
  rw [hc.gcd_eq_one] at hdv
  exact Nat.prime_two.not_dvd_one hdv

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
private theorem check6 :
    ((List.range 8).all fun a => (List.range 8).all fun d =>
    decide (a%2=0 ∧ d%2=0) ||
    (options ((a+0*d)%8)).all fun c0 =>
    (options ((a+1*d)%8)).all fun c1 =>
    (options ((a+2*d)%8)).all fun c2 =>
    (options ((a+3*d)%8)).all fun c3 =>
    (options ((a+4*d)%8)).all fun c4 =>
    (options ((a+5*d)%8)).all fun c5 =>
    decide (¬(c0=1 ∧ c1=1 ∧ c2=1 ∧ c3=1) →
    Nat.gcd c1 c0 ∣ 1 →
    Nat.gcd c2 c0 ∣ 2 →
    Nat.gcd c2 c1 ∣ 1 →
    Nat.gcd c3 c0 ∣ 3 →
    Nat.gcd c3 c1 ∣ 2 →
    Nat.gcd c3 c2 ∣ 1 →
    Nat.gcd c4 c0 ∣ 4 →
    Nat.gcd c4 c1 ∣ 3 →
    Nat.gcd c4 c2 ∣ 2 →
    Nat.gcd c4 c3 ∣ 1 →
    Nat.gcd c5 c0 ∣ 5 →
    Nat.gcd c5 c1 ∣ 4 →
    Nat.gcd c5 c2 ∣ 3 →
    Nat.gcd c5 c3 ∣ 2 →
    Nat.gcd c5 c4 ∣ 1 →
    (Nat.sqrt (c0*c1*c2*c3*c4*c5))^2 = c0*c1*c2*c3*c4*c5 →
    (c0=30 ∧ c1=1 ∧ c2=2 ∧ c3=3 ∧ c4=1 ∧ c5=5) ∨
    (c0=5 ∧ c1=1 ∧ c2=3 ∧ c3=2 ∧ c4=1 ∧ c5=30))) = true := by decide +kernel

theorem classify6 {a d : ℕ} {c x : ℕ → ℕ} (hc : a.Coprime d)
    (h : ∀ i < 6, c i ∣ 30 ∧ a+i*d = c i*(x i)^2)
    (he : ∃ z : ℕ, ∏ i ∈ range 6, c i = z^2)
    (hn : ¬(c 0=1 ∧ c 1=1 ∧ c 2=1 ∧ c 3=1)) :
    (c 0=30 ∧ c 1=1 ∧ c 2=2 ∧ c 3=3 ∧ c 4=1 ∧ c 5=5) ∨
    (c 0=5 ∧ c 1=1 ∧ c 2=3 ∧ c 3=2 ∧ c 4=1 ∧ c 5=30) := by
  have hp := (compatibility hc h he hn).1
  have ho (i : ℕ) (hi : i < 6) := mem_options (h i hi).1 (h i hi).2
  have hv := check6
  rw [List.all_eq_true] at hv
  have hw := hv (a%8) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [List.all_eq_true] at hw
  have ht := hw (d%8) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [Bool.or_eq_true,decide_eq_true_eq] at ht
  have h0 := ht.resolve_left (primitive hc)
  rw [List.all_eq_true] at h0
  have h1 := h0 (c 0) (ho 0 (by decide))
  rw [List.all_eq_true] at h1
  have h2 := h1 (c 1) (ho 1 (by decide))
  rw [List.all_eq_true] at h2
  have h3 := h2 (c 2) (ho 2 (by decide))
  rw [List.all_eq_true] at h3
  have h4 := h3 (c 3) (ho 3 (by decide))
  rw [List.all_eq_true] at h4
  have h5 := h4 (c 4) (ho 4 (by decide))
  rw [List.all_eq_true] at h5
  have h6 := h5 (c 5) (ho 5 (by decide))
  rw [decide_eq_true_eq] at h6
  obtain ⟨z,hz⟩ := he
  simp only [prod_range_succ, prod_range_zero, one_mul] at hz
  apply h6 hn
    (hp 1 (by decide) 0 (by decide))
    (hp 2 (by decide) 0 (by decide))
    (hp 2 (by decide) 1 (by decide))
    (hp 3 (by decide) 0 (by decide))
    (hp 3 (by decide) 1 (by decide))
    (hp 3 (by decide) 2 (by decide))
    (hp 4 (by decide) 0 (by decide))
    (hp 4 (by decide) 1 (by decide))
    (hp 4 (by decide) 2 (by decide))
    (hp 4 (by decide) 3 (by decide))
    (hp 5 (by decide) 0 (by decide))
    (hp 5 (by decide) 1 (by decide))
    (hp 5 (by decide) 2 (by decide))
    (hp 5 (by decide) 3 (by decide))
    (hp 5 (by decide) 4 (by decide))
  rw [hz, Nat.sqrt_eq']

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
private theorem check7 :
    ((List.range 8).all fun a => (List.range 8).all fun d =>
    decide (a%2=0 ∧ d%2=0) ||
    (options ((a+0*d)%8)).all fun c0 =>
    (options ((a+1*d)%8)).all fun c1 =>
    (options ((a+2*d)%8)).all fun c2 =>
    (options ((a+3*d)%8)).all fun c3 =>
    (options ((a+4*d)%8)).all fun c4 =>
    (options ((a+5*d)%8)).all fun c5 =>
    (options ((a+6*d)%8)).all fun c6 =>
    decide (¬(c0=1 ∧ c1=1 ∧ c2=1 ∧ c3=1) →
    Nat.gcd c1 c0 ∣ 1 →
    Nat.gcd c2 c0 ∣ 2 →
    Nat.gcd c2 c1 ∣ 1 →
    Nat.gcd c3 c0 ∣ 3 →
    Nat.gcd c3 c1 ∣ 2 →
    Nat.gcd c3 c2 ∣ 1 →
    Nat.gcd c4 c0 ∣ 4 →
    Nat.gcd c4 c1 ∣ 3 →
    Nat.gcd c4 c2 ∣ 2 →
    Nat.gcd c4 c3 ∣ 1 →
    Nat.gcd c5 c0 ∣ 5 →
    Nat.gcd c5 c1 ∣ 4 →
    Nat.gcd c5 c2 ∣ 3 →
    Nat.gcd c5 c3 ∣ 2 →
    Nat.gcd c5 c4 ∣ 1 →
    Nat.gcd c6 c0 ∣ 6 →
    Nat.gcd c6 c1 ∣ 5 →
    Nat.gcd c6 c2 ∣ 4 →
    Nat.gcd c6 c3 ∣ 3 →
    Nat.gcd c6 c4 ∣ 2 →
    Nat.gcd c6 c5 ∣ 1 →
    (Nat.sqrt (c0*c1*c2*c3*c4*c5*c6))^2 = c0*c1*c2*c3*c4*c5*c6 →
    (c0=5 ∧ c1=1 ∧ c2=2 ∧ c3=3 ∧ c4=1 ∧ c5=5 ∧ c6=6) ∨
    (c0=6 ∧ c1=5 ∧ c2=1 ∧ c3=3 ∧ c4=2 ∧ c5=1 ∧ c6=5))) = true := by decide +kernel

theorem classify7 {a d : ℕ} {c x : ℕ → ℕ} (hc : a.Coprime d)
    (h : ∀ i < 7, c i ∣ 30 ∧ a+i*d = c i*(x i)^2)
    (he : ∃ z : ℕ, ∏ i ∈ range 7, c i = z^2)
    (hn : ¬(c 0=1 ∧ c 1=1 ∧ c 2=1 ∧ c 3=1)) :
    (c 0=5 ∧ c 1=1 ∧ c 2=2 ∧ c 3=3 ∧ c 4=1 ∧ c 5=5 ∧ c 6=6) ∨
    (c 0=6 ∧ c 1=5 ∧ c 2=1 ∧ c 3=3 ∧ c 4=2 ∧ c 5=1 ∧ c 6=5) := by
  have hp := (compatibility hc h he hn).1
  have ho (i : ℕ) (hi : i < 7) := mem_options (h i hi).1 (h i hi).2
  have hv := check7
  rw [List.all_eq_true] at hv
  have hw := hv (a%8) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [List.all_eq_true] at hw
  have ht := hw (d%8) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [Bool.or_eq_true,decide_eq_true_eq] at ht
  have h0 := ht.resolve_left (primitive hc)
  rw [List.all_eq_true] at h0
  have h1 := h0 (c 0) (ho 0 (by decide))
  rw [List.all_eq_true] at h1
  have h2 := h1 (c 1) (ho 1 (by decide))
  rw [List.all_eq_true] at h2
  have h3 := h2 (c 2) (ho 2 (by decide))
  rw [List.all_eq_true] at h3
  have h4 := h3 (c 3) (ho 3 (by decide))
  rw [List.all_eq_true] at h4
  have h5 := h4 (c 4) (ho 4 (by decide))
  rw [List.all_eq_true] at h5
  have h6 := h5 (c 5) (ho 5 (by decide))
  rw [List.all_eq_true] at h6
  have h7 := h6 (c 6) (ho 6 (by decide))
  rw [decide_eq_true_eq] at h7
  obtain ⟨z,hz⟩ := he
  simp only [prod_range_succ, prod_range_zero, one_mul] at hz
  apply h7 hn
    (hp 1 (by decide) 0 (by decide))
    (hp 2 (by decide) 0 (by decide))
    (hp 2 (by decide) 1 (by decide))
    (hp 3 (by decide) 0 (by decide))
    (hp 3 (by decide) 1 (by decide))
    (hp 3 (by decide) 2 (by decide))
    (hp 4 (by decide) 0 (by decide))
    (hp 4 (by decide) 1 (by decide))
    (hp 4 (by decide) 2 (by decide))
    (hp 4 (by decide) 3 (by decide))
    (hp 5 (by decide) 0 (by decide))
    (hp 5 (by decide) 1 (by decide))
    (hp 5 (by decide) 2 (by decide))
    (hp 5 (by decide) 3 (by decide))
    (hp 5 (by decide) 4 (by decide))
    (hp 6 (by decide) 0 (by decide))
    (hp 6 (by decide) 1 (by decide))
    (hp 6 (by decide) 2 (by decide))
    (hp 6 (by decide) 3 (by decide))
    (hp 6 (by decide) 4 (by decide))
    (hp 6 (by decide) 5 (by decide))
  rw [hz, Nat.sqrt_eq']

#print axioms classify6
#print axioms classify7
end JSP546.SmallSquare
