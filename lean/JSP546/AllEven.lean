import JSP546.SharpProof
import JSP546.SharpLoss
import JSP546.SharpTableSound
import JSP546.SharpTables
import JSP546.SharpSuffix
import JSP546.SecondCheckpoint

namespace JSP546
open Finset

theorem square_mid {a d n y : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d)
    (hn : 34≤n) (hu : n≤99) : block a d n ≠ y^2 := by
  intro eq
  by_cases h34 : n≤36
  · obtain ⟨A,hA,hcA,hM,hp⟩ := Sharp.suffix (m:=34) (N:=36) ha hd hc hn hu eq (by omega) (by omega)
    exact Sharp.exclude hA hd hcA (by decide) (by decide) hM hp _ _
      (Sharp.certify (by decide) Sharp.table34 Sharp.loss34)
  by_cases h37 : n≤42
  · obtain ⟨A,hA,hcA,hM,hp⟩ := Sharp.suffix (m:=37) (N:=42) ha hd hc hn hu eq (by omega) (by omega)
    exact Sharp.exclude hA hd hcA (by decide) (by decide) hM hp _ _
      (Sharp.certify (by decide) Sharp.table37 Sharp.loss37)
  by_cases h43 : n≤49
  · obtain ⟨A,hA,hcA,hM,hp⟩ := Sharp.suffix (m:=43) (N:=49) ha hd hc hn hu eq (by omega) (by omega)
    exact Sharp.exclude hA hd hcA (by decide) (by decide) hM hp _ _
      (Sharp.certify (by decide) Sharp.table43 Sharp.loss43)
  by_cases h50 : n≤64
  · obtain ⟨A,hA,hcA,hM,hp⟩ := Sharp.suffix (m:=50) (N:=64) ha hd hc hn hu eq (by omega) (by omega)
    exact Sharp.exclude hA hd hcA (by decide) (by decide) hM hp _ _
      (Sharp.certify (by decide) Sharp.table50 Sharp.loss50)
  obtain ⟨A,hA,hcA,hM,hp⟩ := Sharp.suffix (m:=65) (N:=99) ha hd hc hn hu eq (by omega) (by omega)
  exact Sharp.exclude hA hd hcA (by decide) (by decide) hM hp _ _
    (Sharp.certify (by decide) Sharp.table65 Sharp.loss65)

theorem all_even {a d k y l : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d)
    (hk : 4≤k) (hl : 2 ∣ l) : ∏ i ∈ range k, (a+i*d) ≠ y^l := by
  by_cases hu : k≤34
  · exact even_34 ha hd hc hk hu hl
  obtain ⟨m,rfl⟩ := hl
  rw [Nat.mul_comm 2 m,pow_mul]
  by_cases h : 101≤k
  · exact erdos672_large ha hd hc h (by decide)
  obtain _|n := k
  · omega
  exact square_mid ha hd hc (by omega) (by omega)

theorem short_remaining {a d k y l : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d)
    (hk : 4≤k) (hl : 2≤l) (eq : ∏ i ∈ range k, (a+i*d) = y^l) :
    (k=4 ∧ (cube_row a d 6 1 4 9 ∨ cube_row a d 9 4 1 6)) ∨
    (6 ≤ k ∧ k ≤ 34 ∧ ∃ p z : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ l ∧
       ∏ i ∈ range k, (a+i*d) = z^p) := by
  rcases second_checkpoint ha hd hc hk hl eq with ⟨_,_,_,_,z,hz⟩|h
  · exact (all_even ha hd hc hk (by decide : 2 ∣ 2) hz).elim
  · exact h

#print axioms square_mid
#print axioms all_even
#print axioms short_remaining
end JSP546
