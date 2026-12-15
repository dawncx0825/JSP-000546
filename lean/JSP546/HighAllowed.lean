import JSP546.HighCore
import JSP546.HighDirection

/-! A genuine projective direction survives the tabulated masks. -/
namespace JSP546.High

private theorem live_ne {b t : ℕ} (h : b.testBit t = true) : (b != 0) = true := by
  rw [bne_iff_ne]
  rintro rfl
  simp at h

private theorem keep {q l n t b : ℕ} {c : ℕ → ℕ}
    (hb : b.testBit t = true)
    (h : ∀ i<n, (mask q (i+1) 0 ||| mask q (i+1) (ratio q l (c 0) (c (i+1)))).testBit t = true) :
    survive q l c n b = true := by
  induction n generalizing b with
  | zero => exact live_ne hb
  | succ n ih =>
    have next : (b &&& (mask q (n+1) 0 ||| mask q (n+1)
        (ratio q l (c 0) (c (n+1))))).testBit t = true := by
      rw [Nat.testBit_and,Bool.and_eq_true]
      exact ⟨hb,h n (by omega)⟩
    rw [survive,Bool.and_eq_true]
    exact ⟨live_ne next,ih next (fun i hi => h i (by omega))⟩

theorem allowed_of {a d q l k : ℕ} {c x : ℕ→ℕ}
    (hc : a.Coprime d) (hq : q.Prime) (hl : 2≤l) (hlq : l ∣ q-1) (hk : 2≤k)
    (hkq : k≤q) (h : ∀ i<k, a+i*d=c i*(x i)^l) (hqc : ∀ i<k, ¬q∣c i)
    (ht : table q l k=true) : allowed k l q c=true := by
  rw [allowed,Bool.or_eq_true]
  rcases direction hc hq hl hlq hk h hqc with ⟨t,hq',hd⟩|hd
  · left
    apply keep (t:=t) (by rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]; exact hq')
    intro i hi
    rw [table,List.all_eq_true] at ht
    have h1 := ht i (List.mem_range.mpr hi)
    rw [List.all_eq_true] at h1
    have h2 := h1 t (List.mem_range.mpr hq')
    rw [Nat.testBit_or,Bool.or_eq_true]
    rcases hd (i+1) (by omega) with hz|hz
    · left
      have he : 0 < (q-1)/l := Nat.div_pos (Nat.le_of_dvd (by omega) hlq) (by omega)
      simpa only [hz,zero_pow he.ne',Nat.zero_mod] using h2
    · right
      rw [ratio,hz]
      exact h2
  right
  rw [List.all_eq_true]
  intro i hi
  have hl' := List.mem_range.mp hi
  rw [beq_iff_eq,ratio]
  exact (hd (i+1) (by omega)).resolve_left (by rw [Nat.mod_eq_of_lt (by omega : i+1<q)]; omega)

#print axioms allowed_of
end JSP546.High
