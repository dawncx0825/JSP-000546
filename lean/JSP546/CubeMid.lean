import JSP546.CubeWindowData
import JSP546.CubeWindowCheck
import JSP546.CubeUsable
import JSP546.CubePacketSound
import JSP546.OddHeight

namespace JSP546.CubeMap
open Finset

set_option maxHeartbeats 5000000

private theorem mask_subset : ∀ v ∈ rows 7, ∀ i : Fin 8, ∀ b : Fin 7,
    mask 7 i.val (b.val*v[i.val]?.getD 0) &&& mask 7 i.val b.val =
      mask 7 i.val (b.val*v[i.val]?.getD 0) := by decide +kernel

private theorem subset {v : List ℕ} (hv : v ∈ rows 7) (r s t : List ℕ)
    (n : ℕ) (hn : n≤8) :
    bits 7 (cell r s t v) n &&& bits 7 (base r s t) n = bits 7 (cell r s t v) n := by
  induction n with
  | zero => rw [bits,bits,Nat.and_self]
  | succ n ih =>
    have hh : mask 7 n (cell r s t v n) &&& mask 7 n (base r s t n) = mask 7 n (cell r s t v n) := by
      have h := mask_subset v hv ⟨n,by omega⟩ ⟨base r s t n%7,Nat.mod_lt _ (by decide)⟩
      change mask 7 n (base r s t n * v[n]?.getD 0) &&& mask 7 n (base r s t n) = _
      simpa only [mask,Nat.mod_mul_mod,Nat.mod_mod,cell,base] using h
    rw [bits,bits,Nat.and_assoc,← Nat.and_assoc (mask _ _ _) _ _,Nat.and_comm (mask _ _ _) _,
      Nat.and_assoc _ (mask _ _ _) _,hh,← Nat.and_assoc,ih (by omega)]

theorem cube_mid {a d k y : ℕ} (ha : 0<a) (hd : 0<d) (hc : a.Coprime d)
    (hl : 12 ≤ k) (hu : k≤14) : ∏ i ∈ range k, (a+i*d) ≠ y^3 := by
  intro eq
  obtain ⟨r,hr,s,hs,t,ht,v,hv,x,hx⟩ := window_data ha hd hc hl hu eq
  let c := cell r s t v
  let A := a+3*d
  have hcop : A.Coprime d := (Nat.coprime_add_mul_right_left a d 3).mpr hc
  have check := (List.all_eq_true.mp tested) r hr
  rw [finalRow,List.all_eq_true] at check
  have hh := check s hs
  rw [List.all_eq_true] at hh
  have hh' := hh t ht
  have ht7 := usable hcop (by decide) mask7 (by decide) hx
  have hbase : bits 7 (base r s t) 8 ≠ 0 := by
    intro h
    have hsub := subset hv r s t 8 le_rfl
    rw [h,Nat.and_zero] at hsub
    exact ht7 hsub.symm
  rw [Bool.or_eq_true,beq_iff_eq, List.all_eq_true] at hh'
  have hh'' := hh'.resolve_left hbase v hv
  have hop : possible13 c := by
    refine ⟨⟨A%13,Nat.mod_lt _ (by decide)⟩,⟨d%13,Nat.mod_lt _ (by decide)⟩,?_,?_⟩
    · by_contra! h0
      have hg := Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr h0.1)
        (Nat.dvd_iff_mod_eq_zero.mpr h0.2)
      rw [hcop.gcd_eq_one] at hg
      exact (by decide : ¬13 ∣ 1) hg
    · intro i
      refine ⟨⟨x i.val%13,Nat.mod_lt _ (by decide)⟩,?_⟩
      have he : A+i.val*d=c i.val*(x i.val)^3 := hx i.val i.isLt
      dsimp only
      rw [Nat.mod_add_mod,Nat.add_mod,Nat.mul_mod_mod,← Nat.add_mod,he,
        ← Nat.mul_mod_mod _ ((x i.val%13)^3) 13,← Nat.pow_mod,Nat.mul_mod_mod]
  have fit' : slopes.any (fit c) = true := by
    change (bits 7 c 8 == 0 || bits 9 c 8 == 0 || slopes.any (fit c) || !decide (possible13 c)) = true at hh''
    have ht9 := usable hcop (by decide) mask9 (by decide) hx
    change bits 7 c 8 ≠ 0 at ht7
    change bits 9 c 8 ≠ 0 at ht9
    simpa [ht7,ht9,hop] using hh'' 
  obtain ⟨b,hb,hfit⟩ := List.any_eq_true.mp fit'
  have h := (List.all_eq_true.mp checked.2) b hb
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hh,hl',hr',hn⟩,hp⟩ := h
  have hal : Aligned b A d := by
    intro i hi
    have u := (List.all_eq_true.mp hfit) i (List.mem_range.mpr hi)
    simp only [Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true] at u
    change (coeff b i=0 ∨ coeff b i=c i) ∨ coeff b i=8 ∧ c i=1 at u
    have he : A+i*d=c i*(x i)^3 := hx i hi
    rw [he]
    rcases u with (u|u)|⟨u,u'⟩
    · exact ⟨0,by simp [u]⟩
    · exact ⟨c i*x i,by rw [u]; ring⟩
    · exact ⟨4*x i,by rw [u,u']; ring⟩
  have hb' : block a d (k-1) = y^3 := by
    unfold block
    rwa [Nat.sub_add_cancel (by omega : 1≤k)]
  have hm := OddSharp.height ha hd hc (by decide) hb' (by omega) (by omega)
  have h24 : OddSharp.ceiling (k-1) ≤ 24 := by unfold OddSharp.ceiling; split_ifs <;> omega
  have hu' := hm.trans_le (Nat.pow_le_pow_right (by decide : 0<2) h24)
  have hA := Nat.mul_le_mul_right d (by omega : 3 ≤ k-1)
  have hn' : b.r*d < b.h*A + b.l*d := by
    have hrd := Nat.mul_le_mul_right d hr'
    unfold A
    rw [mul_add,mul_left_comm b.h 3,← mul_assoc 3 b.h d]
    rcases Nat.eq_zero_or_pos b.h with h0|h0
    · rw [h0] at hn hrd ⊢
      have := Nat.mul_pos (by omega : 0 < b.l) hd
      omega
    · have := Nat.mul_pos h0 ha
      omega
  let E := b.h*A+b.l*d-b.r*d
  have e := packet_dvd (E:=E) hcop hal (Nat.sub_add_cancel hn'.le) hp
  have he := checked.1.trans (Nat.le_of_dvd (Nat.sub_pos_of_lt hn') e)
  have h1 := Nat.mul_le_mul_right A hh
  have h2 := Nat.mul_le_mul_right d hl'
  unfold A at *
  omega
#print axioms cube_mid
end JSP546.CubeMap
