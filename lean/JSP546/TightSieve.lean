import JSP546.TightCore
import JSP546.TightCoeffs
import Mathlib.Data.Nat.Sqrt

/-! Short-square sieve with a separate prime support bound at each position. -/
open Nat Finset
namespace JSP546.Tight
private theorem prod_primes (n : ℕ) :
    (primes n).prod = ∏ p ∈ (range n).filter Nat.Prime, p := by
  induction n with
  | zero => simp [primes]
  | succ n ih =>
    rw [Finset.range_add_one, filter_insert]
    unfold primes at *
    rw [List.range_succ,List.filter_append,List.prod_append, ih]
    by_cases hp : n.Prime
    · simp [hp, Finset.prod_insert, Nat.mul_comm]
    · simp [hp]

private theorem mem_divisors {n c : ℕ} (h : c ∣ ∏ p ∈ (range n).filter Nat.Prime, p) :
    c ∈ divisorsOf (primes n) := by
  rw [← prod_primes] at h
  have hp : ∀ p ∈ primes n, p.Prime := by
    intro p hp
    exact of_decide_eq_true (List.mem_filter.mp hp).2
  generalize primes n = ps at h hp ⊢
  induction ps generalizing c with
  | nil => simpa [divisorsOf] using h
  | cons p ps ih =>
    rw [List.prod_cons] at h
    rw [divisorsOf,List.mem_append,List.mem_map]
    have ht := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    have hpp := hp p List.mem_cons_self
    by_cases he : p ∣ c
    · obtain ⟨d,rfl⟩ := he
      exact Or.inr ⟨d,ih (Nat.dvd_of_mul_dvd_mul_left hpp.pos h) ht,rfl⟩
    · exact Or.inl (ih ((hpp.coprime_iff_not_dvd.mpr he).symm.dvd_of_dvd_mul_left h) ht)

private theorem residue_of {a d i v x : ℕ} (h : a+i*d=v*x^2) {m : ℕ} (hm : 0<m) :
    residue m v ((a%m+i*(d%m))%m) = true := by
  rw [residue,List.any_eq_true]
  refine ⟨x%m,List.mem_range.mpr (Nat.mod_lt x hm),?_⟩
  rw [beq_iff_eq, Nat.mod_add_mod, Nat.add_mod, Nat.mul_mod_mod, ← Nat.add_mod, h]
  rw [Nat.mul_mod v (x^2), Nat.pow_mod, ← Nat.mul_mod]

private theorem table_mem {a d i c x n : ℕ} (hv : c ∣ ∏ p ∈ (range n).filter Nat.Prime, p)
    (h : a+i*d=c*x^2) : c ∈ options n ((a%24+i*(d%24))%24) := by
  have hm := mem_divisors hv
  rw [options]
  split_ifs with hn
  · have hu := table_ok ⟨n,by omega⟩
    rw [List.all_eq_true] at hu
    have hx := hu c hm
    rw [List.all_eq_true] at hx
    have hh : ∀ y : Fin 24, y.val^2%24 ∈ qr := by decide +kernel
    have hz := hx ((x%24)^2%24) (hh ⟨x%24,Nat.mod_lt _ (by decide)⟩)
    rw [decide_eq_true_eq, ← Nat.pow_mod, Nat.mul_mod_mod, ← h] at hz
    rw [Nat.mod_add_mod,Nat.add_mod,Nat.mul_mod_mod,← Nat.add_mod]
    exact hz
  · exact List.mem_filter.mpr ⟨hm,residue_of h (by decide)⟩

private theorem primitive {a d : ℕ} (hc : a.Coprime d) (m : ℕ) :
    reject m (a%m) (d%m) = false := by
  let g := Nat.gcd (Nat.gcd (a%m) (d%m)) m
  have hv : g ∣ m := Nat.gcd_dvd_right _ _
  have hh : g ∣ Nat.gcd (a%m) (d%m) := Nat.gcd_dvd_left _ _
  have h₁ : g ∣ a := (Nat.dvd_mod_iff hv).mp (dvd_trans hh (Nat.gcd_dvd_left _ _))
  have h₂ : g ∣ d := (Nat.dvd_mod_iff hv).mp (dvd_trans hh (Nat.gcd_dvd_right _ _))
  have he := Nat.dvd_gcd h₁ h₂
  rw [hc.gcd_eq_one,Nat.dvd_one] at he
  simp [reject, show Nat.gcd (Nat.gcd (a%m) (d%m)) m = 1 from he]

def Data (a d k : ℕ) (c x : ℕ → ℕ) : Prop :=
  ∀ i < k, c i ∣ (∏ p ∈ (range (max i (k-1-i)+1)).filter Nat.Prime, p) ∧
    a+i*d = c i*(x i)^2

def Correct (k : ℕ) (c : ℕ → ℕ) (ps : Bag) : Prop :=
  ∀ p ∈ ps, p.1 < k ∧ p.2 = c p.1

private theorem local_ok {a d k : ℕ} {c x : ℕ → ℕ} {ps : Bag}
    (hc : a.Coprime d) (h : Data a d k c x) (hv : Correct k c ps) :
    localTest 9 ps = true := by
  rw [localTest,List.any_eq_true]
  refine ⟨a%9,List.mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
  rw [List.any_eq_true]
  refine ⟨d%9,List.mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
  rw [primitive hc,Bool.not_false,Bool.true_and,List.all_eq_true]
  intro p hp
  obtain ⟨hi,he⟩ := hv p hp
  rw [he]
  exact residue_of (h _ hi).2 (by decide)

private theorem pick_ok {k i : ℕ} {c : ℕ → ℕ} {ps : Bag}
    (hv : Correct k c ps) (hi : ∃ p ∈ ps, p.1=i) : pick ps i = c i := by
  induction ps with
  | nil => simp at hi
  | cons p ps ih =>
    by_cases he : p.1 = i
    · simpa [pick,he] using (hv p List.mem_cons_self).2
    · have h' := ih (fun q hq => hv q (List.mem_cons_of_mem _ hq)) (by simpa [he] using hi)
      simpa [pick,he] using h'

private theorem get_map (c : ℕ → ℕ) {i j : ℕ} (h : j < i) :
    ((List.range i).map c)[j]? = some (c j) := by
  rw [List.getElem?_eq_getElem (by simpa using h)]
  simp

private theorem mapped (c : ℕ → ℕ) (k : ℕ) :
    ((List.range k).map c).prod = ∏ i ∈ range k, c i := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.prod_range_succ, Finset.prod_range_succ, ih]

theorem sound {a d k : ℕ} {c x : ℕ → ℕ} {goal order : List ℕ}
    (hk : 4 ≤ k) (hc : a.Coprime d) (h : Data a d k c x)
    (he : ∃ z : ℕ, ∏ i ∈ range k, c i = z^2)
    (hn : ¬(c 0=1 ∧ c 1=1 ∧ c 2=1 ∧ c 3=1))
    (hs : check k goal order = true) :
    (List.range k).map c = goal ∨ (List.range k).map c = goal.reverse := by
  have ht (is : List ℕ) (ps : Bag) (hv : Correct k c ps) (hu : ∀ i ∈ is, i < k)
      (hw : ∀ i < k, i ∈ is ∨ ∃ p ∈ ps, p.1 = i)
      (hz : scan k (a%24) (d%24) goal is ps = true) :
      (List.range k).map c = goal ∨ (List.range k).map c = goal.reverse := by
    induction is generalizing ps with
    | nil =>
      have hm : (List.range k).map (pick ps) = (List.range k).map c := by
        apply List.map_congr_left
        intro i hi
        exact pick_ok hv ((hw i (List.mem_range.mp hi)).resolve_left (by simp))
      rw [scan,finish] at hz
      rw [hm,decide_eq_true_eq, mapped] at hz
      apply hz
      · obtain ⟨z,hz'⟩ := he
        rw [hz',Nat.sqrt_eq']
      · simpa only [get_map c (by omega : 0 < k), get_map c (by omega : 1 < k),
          get_map c (by omega : 2 < k), get_map c (by omega : 3 < k), Option.some.injEq] using hn
      · exact local_ok hc h hv
    | cons i is ih =>
      have hi := hu i List.mem_cons_self
      have hm : c i ∈ options (max i (k-1-i)+1) ((a%24+i*(d%24))%24) :=
        table_mem (h _ hi).1 (h _ hi).2
      have hv' : compatible i (c i) ps = true := by
        rw [compatible,List.all_eq_true]
        intro p hp
        obtain ⟨hj,hp'⟩ := hv p hp
        rw [hp',decide_eq_true_eq]
        have ha : (c i).gcd (c p.1) ∣ a+i*d := by
          rw [(h i hi).2]
          exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
        have hb : (c i).gcd (c p.1) ∣ a+p.1*d := by
          rw [(h p.1 hj).2]
          exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
        exact ⟨common_dvd_gap hc ha hb, common_dvd_gap hc hb ha⟩
      rw [scan,List.all_eq_true] at hz
      have hz' := hz (c i) hm
      rw [hv',Bool.not_true,Bool.false_or] at hz'
      refine ih ((i,c i)::ps) ?_ (fun j hj => hu j (List.mem_cons_of_mem _ hj)) ?_ hz'
      · intro p hp
        rcases List.mem_cons.mp hp with rfl|hp
        · exact ⟨hi,rfl⟩
        · exact hv p hp
      · intro j hj
        rcases hw j hj with hm|⟨p,hp,he⟩
        · rcases List.mem_cons.mp hm with rfl|hm
          · exact Or.inr ⟨_,List.mem_cons_self,rfl⟩
          · exact Or.inl hm
        · exact Or.inr ⟨p,List.mem_cons_of_mem _ hp,he⟩
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at hs
  obtain ⟨⟨hl,hu⟩,hs⟩ := hs
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at hl hu
  rw [List.all_eq_true] at hs
  have hs' := hs (a%24) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [List.all_eq_true] at hs'
  have hs'' := hs' (d%24) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [primitive hc,Bool.false_or] at hs''
  exact ht order [] (by simp [Correct]) hu (fun i hi => Or.inl (hl i hi)) hs''

#print axioms sound
end JSP546.Tight
