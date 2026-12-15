import JSP546.CenterCore
import JSP546.TightCoeffs
import JSP546.Four

/-! Every term in the middle eleven has a small squarefree support. The
five bitsets retain all possible residues of the progression at every step. -/
open Nat Finset
namespace JSP546

def CenterCase (a d L : ℕ) (rev : Bool) : Prop :=
  ∃ b h : ℕ, ((0 ≤ b ∧ b ≤ 12 ∧ h=1) ∨ (b=1 ∧ h=2)) ∧
    ∀ i : ℕ, i ≤ 10 → ∃ r : ℕ, (b+i*h)*(a+(L+(if rev then 10-i else i))*d) = r^2

namespace Center
open Tight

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

private theorem dvd_support {n n' c : ℕ} (hn : n ≤ n')
    (hc : c ∣ ∏ p ∈ (range n).filter Nat.Prime, p) :
    c ∣ ∏ p ∈ (range n').filter Nat.Prime, p :=
  hc.trans (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) (filter_subset_filter Nat.Prime (range_mono hn)))

private theorem mem_candidates {a d i c x n : ℕ} (hi : i < 11) (hle : n ≤ radius i)
    (hv : c ∣ ∏ p ∈ (range n).filter Nat.Prime, p)
    (h : a+i*d=c*x^2) : c ∈ candidates i ((a%24+i*(d%24))%24) := by
  have hh : ∀ y : Fin 24, y.val^2%24 ∈ qr := by decide +kernel
  have hz : (a%24+i*(d%24))%24 = (c*((x%24)^2%24))%24 := by
    rw [Nat.mod_add_mod,Nat.add_mod,Nat.mul_mod_mod,← Nat.add_mod,h,
      ← Nat.pow_mod, Nat.mul_mod_mod]
  rw [hz,candidates]
  split_ifs with hn
  · have hu := table_ok ⟨radius i,by omega⟩
    rw [List.all_eq_true] at hu
    have hx := hu c (mem_divisors (dvd_support hle hv))
    rw [List.all_eq_true] at hx
    exact of_decide_eq_true (hx _ (hh ⟨x%24,Nat.mod_lt _ (by decide)⟩))
  · have hu := table19_ok
    rw [List.all_eq_true] at hu
    have hn' : (∏ p ∈ (range 23).filter Nat.Prime, p) =
        ∏ p ∈ (range 20).filter Nat.Prime, p := by decide +kernel
    have hh' := dvd_support (show n ≤ 23 by unfold radius at hle; omega) hv
    rw [hn'] at hh'
    have hx := hu c (mem_divisors hh')
    rw [List.all_eq_true] at hx
    exact of_decide_eq_true (hx _ (hh ⟨x%24,Nat.mod_lt _ (by decide)⟩))

def Live (m a d b : ℕ) : Prop := b.testBit (a%m*m+d%m) = true

private theorem full_live {m : ℕ} (hm : 0 < m) (a d : ℕ) : Live m a d (full m) := by
  rw [Live,full,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  have ha := Nat.mod_lt a hm
  have hd := Nat.mod_lt d hm
  have h := Nat.mul_le_mul_right m (show a%m+1 ≤ m by omega)
  rw [Nat.add_mul,one_mul] at h
  omega

private theorem live_ne {m a d b : ℕ} (h : Live m a d b) : b ≠ 0 := by
  rintro rfl
  simp [Live] at h

private theorem shift_aux {a y m : ℕ} (ha : a < m) (hy : y < m) :
    ((a+y)%m+m-y)%m = a := by
  by_cases hh : a+y < m
  · rw [Nat.mod_eq_of_lt hh, show a+y+m-y=a+m by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt ha]
  · rw [Nat.mod_eq_sub_mod (by omega : a+y ≥ m),
      Nat.mod_eq_of_lt (by omega : a+y-m<m),show a+y-m+m-y=a by omega, Nat.mod_eq_of_lt ha]

private theorem step_live {a d i c x m t : ℕ} (hc : a.Coprime d) (hm : 0 < m)
    (ht : rowCheck m = true) (hi : i < 11) (he : a+i*d=c*x^2)
    (hb : Live m a d t) : Live m a d (t &&& mask m i c) := by
  have hz : shift m i (c%m) (d%m) (x%m) = a%m := by
    unfold shift
    rw [Nat.mod_mul_mod,← Nat.mul_mod_mod c ((x%m)^2) m,← Nat.pow_mod, Nat.mul_mod_mod,← he]
    have h : (a+i*d)%m = (a%m+i*(d%m)%m)%m := by rw [Nat.mul_mod_mod,← Nat.add_mod]
    rw [h]
    exact shift_aux (Nat.mod_lt _ hm) (Nat.mod_lt _ hm)
  rw [rowCheck,List.all_eq_true] at ht
  have h₁ := ht i (List.mem_range.mpr hi)
  rw [List.all_eq_true] at h₁
  have h₂ := h₁ (c%m) (List.mem_range.mpr (Nat.mod_lt _ hm))
  rw [List.all_eq_true] at h₂
  have h₃ := h₂ (d%m) (List.mem_range.mpr (Nat.mod_lt _ hm))
  rw [List.all_eq_true] at h₃
  have h₄ := h₃ (x%m) (List.mem_range.mpr (Nat.mod_lt _ hm))
  rw [Live, Nat.testBit_and, Bool.and_eq_true]
  exact ⟨hb,by simpa only [hz,primitive hc,Bool.false_or,mask,Nat.mod_mod] using h₄⟩

def Data (a d : ℕ) (c x : ℕ → ℕ) : Prop :=
  ∀ i < 11, c i ∣ (∏ p ∈ (range (radius i)).filter Nat.Prime, p) ∧
    a+i*d = c i*(x i)^2

def Correct (c : ℕ → ℕ) (ps : Bag) : Prop :=
  ∀ p ∈ ps, p.1 < 11 ∧ p.2 = c p.1

def Complete (ps : Bag) : Prop := ∀ i < 11, ∃ p ∈ ps, p.1 = i

private theorem survive {a d : ℕ} {c x : ℕ → ℕ} (hc : a.Coprime d)
    (h : Data a d c x) (hs : check (a%24) = true) :
    ∃ ps, Correct c ps ∧ Complete ps ∧ finalCheck ps = true := by
  have ht (is : List ℕ) (ps : Bag) (u v w y z : ℕ)
      (hu : Live 5 a d u) (hv : Live 7 a d v) (hw : Live 9 a d w)
      (hy : Live 11 a d y) (hz : Live 13 a d z)
      (hp : Correct c ps) (hr : ∀ i ∈ is, i < 11)
      (hf : ∀ i < 11, i ∈ is ∨ ∃ p ∈ ps, p.1=i)
      (hb : scan (a%24) (d%24) is ps u v w y z = true) :
      ∃ qs, Correct c qs ∧ Complete qs ∧ finalCheck qs = true := by
    induction is generalizing ps u v w y z with
    | nil =>
      exact ⟨ps,hp,fun i hi => (hf i hi).resolve_left (by simp),by simpa [scan] using hb⟩
    | cons i is ih =>
      have hi := hr i List.mem_cons_self
      have hv' : compatible i (c i) ps = true := by
        rw [compatible,List.all_eq_true]
        intro p hm
        obtain ⟨hj,hp'⟩ := hp p hm
        rw [hp',decide_eq_true_eq]
        have ha : (c i).gcd (c p.1) ∣ a+i*d := by
          rw [(h i hi).2]
          exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
        have hh : (c i).gcd (c p.1) ∣ a+p.1*d := by
          rw [(h p.1 hj).2]
          exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
        exact ⟨common_dvd_gap hc ha hh,common_dvd_gap hc hh ha⟩
      have f₅ := step_live hc (by decide) mask5 hi (h i hi).2 hu
      have f₇ := step_live hc (by decide) mask7 hi (h i hi).2 hv
      have f₉ := step_live hc (by decide) mask9 hi (h i hi).2 hw
      have f₁₁ := step_live hc (by decide) mask11 hi (h i hi).2 hy
      have f₁₃ := step_live hc (by decide) mask13 hi (h i hi).2 hz
      rw [scan,List.all_eq_true] at hb
      have hb' := hb (c i) (mem_candidates hi le_rfl (h _ hi).1 (h _ hi).2)
      refine ih ((i,c i)::ps) _ _ _ _ _ f₅ f₇ f₉ f₁₁ f₁₃ ?_
        (fun j hj => hr j (List.mem_cons_of_mem _ hj)) ?_ ?_
      · intro p hm
        rcases List.mem_cons.mp hm with rfl|hm
        · exact ⟨hi,rfl⟩
        · exact hp p hm
      · intro j hj
        rcases hf j hj with hm|⟨p,hp',he⟩
        · rcases List.mem_cons.mp hm with rfl|hm
          · exact Or.inr ⟨_,List.mem_cons_self,rfl⟩
          · exact Or.inl hm
        · exact Or.inr ⟨p,List.mem_cons_of_mem _ hp',he⟩
      · simpa [hv',live_ne f₅,live_ne f₇,live_ne f₉,live_ne f₁₁,live_ne f₁₃] using hb'
  rw [check,List.all_eq_true] at hs
  have hs' := hs (d%24) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [primitive hc,Bool.false_or] at hs'
  refine ht order [] _ _ _ _ _ (full_live (by decide) a d) (full_live (by decide) a d)
    (full_live (by decide) a d) (full_live (by decide) a d) (full_live (by decide) a d)
    (by simp [Correct]) ?_ ?_ hs'
  · simp [order]
  · have ho : ∀ i : Fin 11, i.val ∈ order := by decide
    exact fun i hi => Or.inl (ho ⟨i,hi⟩)


private theorem orient {a d L : ℕ} {c x : ℕ → ℕ} {ps : Bag} {rev : Bool}
    (h : Data (a+L*d) d c x) (hv : Correct c ps) (hf : Complete ps)
    (hs : choices.any (possible ps rev) = true) : CenterCase a d L rev := by
  rw [List.any_eq_true] at hs
  obtain ⟨⟨b,u⟩,hb,hw⟩ := hs
  refine ⟨b,u,?_,?_⟩
  · rw [choices,List.mem_cons,List.mem_map] at hb
    rcases hb with h1|⟨b',hm,h2⟩
    · right
      exact Prod.mk.inj h1
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h2
      exact Or.inl ⟨Nat.zero_le _,Nat.le_of_lt_succ (List.mem_range.mp hm),rfl⟩
  · intro i hi
    let j := if rev then 10-i else i
    have hj : j < 11 := by unfold j; split <;> omega
    have hj' : (if rev then 10-j else j) = i := by unfold j; split <;> omega
    obtain ⟨p,hp,hj0⟩ := hf j hj
    have hp' : p.2 = c j := by simpa only [hj0] using (hv p hp).2
    rw [possible,List.all_eq_true] at hw
    have hz := hw p hp
    simp only [hj0,hj',hp',beq_iff_eq] at hz
    refine ⟨((b+i*u)*c j).sqrt * x j,?_⟩
    change (b+i*u)*(a+(L+j)*d) = _
    rw [Nat.add_mul L j d,← Nat.add_assoc a (L*d) (j*d),(h j hj).2,mul_pow,hz,mul_assoc]

theorem sound {a d y k : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d)
    (hl : 20≤k) (hu : k≤34) (eq : ∏ i ∈ range k, (a+i*d) = y^2)
    (cert : ∀ i < 24, check i = true) :
    ∃ L : ℕ, 4 ≤ L ∧ L ≤ 11 ∧ L+10 < k ∧
      (CenterCase a d L false ∨ CenterCase a d L true) := by
  let L := (k-11)/2
  have hL : 4 ≤ L ∧ L ≤ 11 ∧ L+10 < k ∧ k-1-L ≤ 22 := by unfold L; omega
  refine ⟨L,hL.1,hL.2.1,hL.2.2.1,?_⟩
  obtain ⟨c,x,h,_,_⟩ := tight_square_coeffs ha hd hc (by omega) eq
  let C := fun i => c (L+i)
  let X := fun i => x (L+i)
  have hd' : Data (a+L*d) d C X := by
    intro i hi
    obtain ⟨hm,he⟩ := h (L+i) (by omega)
    refine ⟨dvd_support ?_ hm,?_⟩
    · unfold radius
      omega
    · simpa only [Nat.add_mul,← Nat.add_assoc] using he
  have hc' := (Nat.coprime_add_mul_right_left a d L).mpr hc
  obtain ⟨ps,hp,hf,hs⟩ := survive hc' hd' (cert _ (Nat.mod_lt _ (by decide)))
  rw [finalCheck,Bool.or_eq_true,Bool.or_eq_true] at hs
  rcases hs with (ho|hs)|hs
  · exfalso
    apply four_square (a+L*d) d (∏ i ∈ range 4, X i) (by omega) hd hc'.gcd_eq_one
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i hi
    have hi' : i < 11 := by have := mem_range.mp hi; omega
    obtain ⟨p,hm,hi0⟩ := hf i hi'
    rw [List.all_eq_true] at ho
    have h1 := ho p hm
    rw [beq_iff_eq,(hp p hm).2,hi0] at h1
    rw [(hd' i hi').2,h1,one_mul]
  · exact Or.inl (orient hd' hp hf hs)
  · exact Or.inr (orient hd' hp hf hs)

#print axioms sound
end Center
end JSP546
