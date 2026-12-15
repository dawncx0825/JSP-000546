import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases

/-! Finite checks for the square classes in the descent at 105 and 210. -/
namespace JSP546.Eight

private def D105 : List ℕ := [1,3,5,7,15,21,35,105]
private def D210 : List ℕ := [1,2,3,5,6,7,10,14,15,21,30,35,42,70,105,210]
private def sqs (p : ℕ) : List ℕ := if p = 3 then [0,1] else [0,1,4]
private def values (p g : ℕ) : List ℕ := (sqs p).map fun x => g*x%p

private def test (p g h j : ℕ) : Bool :=
  (values p g).any fun a =>
  (values p (105/g)).any fun b =>
  (values p h).any fun c =>
  ((a+b) % (if p=8 then 2 else p) != 0) &&
  ((a+b+c)%p ∈ values p (105/h)) &&
  ((a+c)%p ∈ values p j) &&
  ((b+c)%p ∈ values p (210/j))

private def table : Bool :=
  D105.all fun g => D105.all fun h => D210.all fun j =>
  !(test 3 g h j && test 5 g h j && test 8 g h j) ||
  ((g == 105/h) && (g == j)) ||
  ((105/g == 105/h) && (105/g == 210/j))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private theorem table_ok : table = true := by decide +kernel

private theorem mem105 {g : ℕ} (hg : g ∣ 105) : g ∈ D105 := by
  have hh : ∀ i : Fin 106, i.val ∣ 105 → i.val ∈ D105 := by decide +kernel
  exact hh ⟨g,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hg)⟩ hg

private theorem mem210 {g : ℕ} (hg : g ∣ 210) : g ∈ D210 := by
  have hh : ∀ i : Fin 211, i.val ∣ 210 → i.val ∈ D210 := by decide +kernel
  exact hh ⟨g,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hg)⟩ hg

private theorem squares (p x : ℕ) (hp : p=3 ∨ p=5 ∨ p=8) :
    x^2%p ∈ sqs p := by
  rw [Nat.pow_mod]
  rcases hp with rfl|rfl|rfl
  · have h := Nat.mod_lt x (by decide : 0 < 3)
    interval_cases x%3 <;> decide
  · have h := Nat.mod_lt x (by decide : 0 < 5)
    interval_cases x%5 <;> decide
  · have h := Nat.mod_lt x (by decide : 0 < 8)
    interval_cases x%8 <;> decide

private theorem represent {p x g z : ℕ} (hp : p=3 ∨ p=5 ∨ p=8) (he : x=g*z^2) :
    x%p ∈ values p g := by
  exact List.mem_map.mpr ⟨z^2%p, squares p z hp, by rw [he,Nat.mul_mod_mod]⟩

private theorem test_ok {p a b c g h j A B C D E F : ℕ} (hp : p=3 ∨ p=5 ∨ p=8)
    (ho : (a+b) % (if p=8 then 2 else p) ≠ 0)
    (ha : a=g*A^2) (hb : b=105/g*B^2) (hc : c=h*C^2)
    (hd : a+b+c=105/h*D^2) (he : a+c=j*E^2) (hf : b+c=210/j*F^2) :
    test p g h j = true := by
  refine List.any_eq_true.mpr ⟨a%p,represent hp ha,?_⟩
  refine List.any_eq_true.mpr ⟨b%p,represent hp hb,?_⟩
  refine List.any_eq_true.mpr ⟨c%p,represent hp hc,?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
    Nat.add_mod_mod, Nat.mod_add_mod]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · rcases hp with rfl|rfl|rfl <;> simp at ho ⊢ <;> omega
  · rw [Nat.add_mod (a%p+b%p) c, ← Nat.add_mod a b, ← Nat.add_mod]
    exact represent hp hd
  · simpa only [Nat.add_mod_mod, Nat.mod_add_mod, ← Nat.add_mod] using represent hp he
  · simpa only [Nat.add_mod_mod, Nat.mod_add_mod, ← Nat.add_mod] using represent hp hf

theorem classes {a b c g h j A B C D E F : ℕ}
    (hg : g ∣ 105) (hh : h ∣ 105) (hj : j ∣ 210)
    (h3 : (a+b)%3 ≠ 0) (h5 : (a+b)%5 ≠ 0) (h2 : (a+b)%2 ≠ 0)
    (ha : a=g*A^2) (hb : b=105/g*B^2) (hc : c=h*C^2)
    (hd : a+b+c=105/h*D^2) (he : a+c=j*E^2) (hf : b+c=210/j*F^2) :
    (g=105/h ∧ g=j) ∨ (105/g=105/h ∧ 105/g=210/j) := by
  have ht := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp table_ok g (mem105 hg)) h (mem105 hh)) j (mem210 hj)
  have e3 := test_ok (p:=3) (by decide) h3 ha hb hc hd he hf
  have e5 := test_ok (p:=5) (by decide) h5 ha hb hc hd he hf
  have e8 := test_ok (p:=8) (by decide) h2 ha hb hc hd he hf
  simpa only [e3,e5,e8,Bool.and_true,Bool.not_true,Bool.false_or,
    Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] using ht

#print axioms classes
end JSP546.Eight
