import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases

/-! A residue test for arbitrary coefficients in a simultaneous two-square descent. -/
namespace JSP546.Grid

private def squares (p : ℕ) : List ℕ :=
  if p = 3 then [0,1] else if p = 5 ∨ p = 8 then [0,1,4]
  else if p = 7 then [0,1,2,4] else if p = 11 then [0,1,3,4,5,9]
  else if p = 13 then [0,1,3,4,9,10,12]
  else (List.range p).map fun x => x^2%p

private def values (p g : ℕ) : List ℕ := (squares p).map fun x => g*x%p

private def test (p A C B g h j : ℕ) : Bool :=
  p == 0 || (values p g).any fun a =>
  (values p (A/g)).any fun b =>
  (values p h).any fun c =>
  ((if p = 8 then (a+b)%2 == 1 else decide (p*p ∣ A ∨ a≠0 ∨ b≠0)) &&
  ((a+b+c)%p ∈ values p (C/h)) &&
  ((a+c)%p ∈ values p j) &&
  ((b+c)%p ∈ values p (B/j)))

private def covers (n : ℕ) (D : List ℕ) : Bool :=
  (List.range (n+1)).all fun x => !(decide (x ∣ n)) || D.contains x

def check (A C B : ℕ) (P G H J : List ℕ) : Bool :=
  covers A G && covers C H && covers B J &&
  G.all fun g => H.all fun h => J.all fun j =>
  !(P.all fun p => test p A C B g h j) ||
  ((g == C/h) && (g == j)) ||
  ((A/g == C/h) && (A/g == B/j))

private theorem mem_of_dvd {g n : ℕ} {D : List ℕ} (hc : covers n D = true)
    (hn : 0<n) (hg : g ∣ n) : g ∈ D := by
  have hh := List.all_eq_true.mp hc g (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hn hg)))
  simpa [hg] using hh

private theorem squares_mem (p x : ℕ) (hp : 0 < p) : x^2%p ∈ squares p := by
  rw [Nat.pow_mod]
  have hl := Nat.mod_lt x hp
  unfold squares
  split
  · subst p; interval_cases x%3 <;> decide
  split
  · rename_i h
    rcases h with rfl|rfl
    · interval_cases x%5 <;> decide
    · interval_cases x%8 <;> decide
  split
  · subst p; interval_cases x%7 <;> decide
  split
  · subst p; interval_cases x%11 <;> decide
  split
  · subst p; interval_cases x%13 <;> decide
  exact List.mem_map.mpr ⟨x%p,List.mem_range.mpr hl,rfl⟩

private theorem represent {p x g z : ℕ} (hp : 0<p) (he : x=g*z^2) :
    x%p ∈ values p g := by
  exact List.mem_map.mpr ⟨z^2%p, squares_mem p z hp, by rw [he,Nat.mul_mod_mod]⟩

private theorem test_ok {a b c g h j A B C X Y Z D E F m : ℕ} (p : ℕ)
    (hab : a*b=A*m^2) (hcop : (a+b).Coprime m) (ho : Odd (a+b))
    (ha : a=g*X^2) (hb : b=A/g*Y^2) (hc : c=h*Z^2)
    (hd : a+b+c=C/h*D^2) (he : a+c=j*E^2) (hf : b+c=B/j*F^2) :
    test p A C B g h j = true := by
  by_cases hp : p=0
  · simp [test,hp]
  have hp' : 0<p := Nat.pos_of_ne_zero hp
  unfold test; rw [Bool.or_eq_true]; right
  refine List.any_eq_true.mpr ⟨a%p,represent hp' ha,?_⟩
  refine List.any_eq_true.mpr ⟨b%p,represent hp' hb,?_⟩
  refine List.any_eq_true.mpr ⟨c%p,represent hp' hc,?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.add_mod_mod, Nat.mod_add_mod]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · split
    · subst p
      have := Nat.odd_iff.mp ho
      exact beq_iff_eq.mpr (by omega)
    · apply decide_eq_true
      by_cases ha' : a%p=0
      · by_cases hb' : b%p=0
        · left
          have hpa := Nat.dvd_of_mod_eq_zero ha'
          have hpb := Nat.dvd_of_mod_eq_zero hb'
          have hpab := hcop.of_dvd_left (Nat.dvd_add hpa hpb)
          exact ((hpab.mul_left hpab).pow_right 2).dvd_of_dvd_mul_right
            (show p*p ∣ A*m^2 by rw [← hab]; exact Nat.mul_dvd_mul hpa hpb)
        · exact Or.inr (Or.inr hb')
      · exact Or.inr (Or.inl ha')
  · rw [Nat.add_mod (a%p+b%p) c, ← Nat.add_mod a b, ← Nat.add_mod]
    exact represent hp' hd
  · exact represent hp' he
  · exact represent hp' hf

theorem classes {P G H J : List ℕ} {a b c g h j A B C X Y Z D E F m : ℕ}
    (ok : check A C B P G H J = true) (hA : 0<A) (hC : 0<C) (hB : 0<B)
    (hg : g ∣ A) (hh : h ∣ C) (hj : j ∣ B)
    (hab : a*b=A*m^2) (hcop : (a+b).Coprime m) (ho : Odd (a+b))
    (ha : a=g*X^2) (hb : b=A/g*Y^2) (hc : c=h*Z^2)
    (hd : a+b+c=C/h*D^2) (he : a+c=j*E^2) (hf : b+c=B/j*F^2) :
    (g=C/h ∧ g=j) ∨ (A/g=C/h ∧ A/g=B/j) := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨oG,oH⟩,oJ⟩,ot⟩ := ok
  have ht := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp ot g (mem_of_dvd oG hA hg))
    h (mem_of_dvd oH hC hh)) j (mem_of_dvd oJ hB hj)
  have e : (P.all fun p => test p A C B g h j) = true :=
    List.all_eq_true.mpr fun p _ => test_ok p hab hcop ho ha hb hc hd he hf
  simpa only [e,Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] using ht

#print axioms classes
end JSP546.Grid
