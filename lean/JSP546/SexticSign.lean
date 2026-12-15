import JSP546.SexticPair
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Resolve the sign ambiguity using the two twists of a rational candidate. -/
namespace JSP546.Sextic
open Polynomial
noncomputable section

private lemma formF : Fq = X^6-C 3*X^3+C 9 := by
  simp [Fq,F,map_ofNat]
private lemma degF : Fq.natDegree = 6 := by rw [formF]; compute_degree!
private lemma monF : Fq.Monic := by
  rw [Monic,leadingCoeff,degF,formF]
  norm_num [coeff_X_pow,coeff_C_mul_X_pow,coeff_C]
private lemma degV (u b w : ℤ) : (Uq u b w).natDegree ≤ 2 := by
  simp [Uq,U]
  compute_degree!

private lemma padded {f g : ℚ[X]} {m n : ℕ} (hg : g.natDegree ≤ n) :
    resultant f g m n = f.coeff m ^ (n-g.natDegree) * resultant f g m g.natDegree := by
  have h := resultant_add_right_deg f g m g.natDegree (n-g.natDegree) le_rfl
  rwa [Nat.add_sub_of_le hg] at h

private lemma resmul {f g h : ℚ[X]} {m i j : ℕ} (hf : f.natDegree ≤ m)
    (hg : g.natDegree ≤ i) (hh : h.natDegree ≤ j) :
    resultant f (g*h) m (i+j) = resultant f g m i * resultant f h m j := by
  have he := resultant_add_right_deg f (g*h) m (g.natDegree+h.natDegree)
    (i-g.natDegree+(j-h.natDegree)) natDegree_mul_le
  rw [show g.natDegree+h.natDegree+(i-g.natDegree+(j-h.natDegree))=i+j by omega,
    resultant_mul_right _ _ _ _ hf,pow_add] at he
  rw [he,padded hg,padded hh]
  ring

private lemma trim {f g : ℚ[X]} (hf : f.Monic) {m n : ℕ} (hm : f.natDegree = m)
    (hg : g.natDegree ≤ n) :
    resultant f g m n = resultant f g := by
  subst m
  rw [padded hg,← leadingCoeff,hf.leadingCoeff,one_pow,one_mul]

private lemma res_congr {f g h : ℚ[X]} (hf : f.Monic) (hdiv : f ∣ g-h) :
    resultant f g = resultant f h := by
  obtain ⟨p,hp⟩ := hdiv
  let k := g.natDegree + h.natDegree + p.natDegree + f.natDegree
  have hg : g.natDegree ≤ k := by unfold k; omega
  have hh : h.natDegree ≤ k := by unfold k; omega
  have hd : p.natDegree + f.natDegree ≤ k := by unfold k; omega
  rw [← trim hf rfl hg,← trim hf rfl hh,show g=h+f*p from by rw [← hp];ring]
  exact resultant_add_mul_right f h p _ _ hd le_rfl

private lemma res_mul_monic {f : ℚ[X]} (hf : f.Monic) (g h : ℚ[X]) :
    resultant f (g*h) = resultant f g * resultant f h := by
  rw [← trim hf rfl natDegree_mul_le]
  exact resultant_mul_right f g h _ le_rfl

private lemma res_twist : resultant Fq twist = 27 := by
  have hd : twist.natDegree=3 := by unfold twist;compute_degree!
  have hl : twist.coeff 3 = 2/3 := by
    norm_num [twist,coeff_X_pow,coeff_C_mul_X_pow,coeff_one]
  have he : Fq = C (27/4:ℚ)+twist*(C (9/4:ℚ)*twist) := by
    have h1 : C (9/4:ℚ) * C (2/3:ℚ)^2 = 1 := by
      rw [← map_pow,← map_mul];norm_num
    have h2 : C (9/4:ℚ) * C (2/3:ℚ)*2 = C 3 := by
      rw [← map_ofNat C 2,← map_mul,← map_mul];norm_num
    have h3 : C (27/4:ℚ)+C (9/4:ℚ) = C 9 := by rw [← map_add];norm_num
    rw [formF,twist]
    linear_combination -X^6*h1 + X^3*h2 - h3
  have hp : (C (9/4:ℚ)*twist).natDegree+3≤6 := by
    rw [natDegree_C_mul (by norm_num),hd]
  change resultant Fq twist Fq.natDegree twist.natDegree = 27
  rw [degF,hd,resultant_comm,he,resultant_add_mul_right _ _ _ _ _ hp hd.le,resultant_C_right,hl]
  norm_num

private lemma copF {A : ℚ[X]} (hi : Irreducible Fq) (ha : A ≠ 0)
    (hd : A.natDegree < 6) : IsCoprime Fq A := by
  rw [Irreducible.coprime_iff_not_dvd hi]
  intro hdv
  have hh := natDegree_le_of_dvd hdv ha
  rw [degF] at hh
  omega

private lemma pair_norm {V A B : ℚ[X]} {c l : ℚ} (hV : V.natDegree ≤ 2)
    (h : Pair V c A B l) :
    l * resultant Fq A = -c^3 * resultant V A 2 3 * resultant Fq B := by
  have hA := h.A_deg
  have hB := h.B_deg
  have ha : l^3 * resultant Fq A =
      (-c)^3 * resultant V A 2 3 * (resultant B A 2 3)^2 := by
    have he : C l * Fq = C (-c)*(V*(B*B)) + A*A := by rw [← h.eqn,map_neg];ring
    have hc := resultant_add_mul_right A (C (-c)*(V*(B*B))) A 3 6 (by omega) hA
    rw [← he,resultant_C_mul_right,resultant_C_mul_right,
      resmul hA hV (show (B*B).natDegree ≤ 2+2 from
        natDegree_mul_le.trans (by omega)),resmul hA hB hB,
      resultant_comm A Fq, resultant_comm A V, resultant_comm A B,
      trim monF degF hA] at hc
    norm_num at hc
    rw [hc]
    ring
  have hb : l^2 * resultant Fq B = (resultant B A 2 3)^2 := by
    have he : C l * Fq = A*A + B*(-C c*V*B) := by rw [← h.eqn];ring
    have hd : (-C c*V*B).natDegree + 2 ≤ 6 := by
      have h1 : (-C c*V).natDegree ≤ 2 := by
        refine natDegree_mul_le.trans ?_;simp;exact hV
      have h2 := natDegree_mul_le (p := -C c*V) (q := B)
      omega
    have hc := resultant_add_mul_right B (A*A) (-C c*V*B) 2 6 hd hB
    rw [← he,resultant_C_mul_right,resmul hB hA hA,resultant_comm B Fq,trim monF degF hB] at hc
    norm_num at hc
    rw [hc];ring
  rw [← hb] at ha
  apply mul_left_cancel₀ (pow_ne_zero 2 h.l_ne)
  linear_combination ha

private lemma deg_two {V A B : ℚ[X]} {c l : ℚ} (hV : V.natDegree ≤ 2)
    (h : Pair V c A B l) (hn : ¬ ∃ t : ℚ,l=t^2) : V.natDegree = 2 := by
  by_contra hh
  have hd : (C c*V*B^2).natDegree < 6 := by
    have h₁ : (C c*V).natDegree ≤ 1 := natDegree_mul_le.trans (by rw [natDegree_C];omega)
    have h₂ : (B^2).natDegree ≤ 4 := natDegree_pow_le_of_le 2 h.B_deg
    exact natDegree_mul_le.trans_lt (by omega)
  apply hn
  refine ⟨A.coeff 3,?_⟩
  have he := congrArg (fun P : ℚ[X] => P.coeff 6) h.eqn
  have hh' : (A^2).coeff 6 = (A.coeff 3)^2 := coeff_pow_of_natDegree_le h.A_deg
  have hF : Fq.coeff 6 = 1 := by rw [← degF,← leadingCoeff,monF.leadingCoeff]
  change (A^2-C c*V*B^2).coeff 6 = (C l*Fq).coeff 6 at he
  rw [coeff_sub,hh',coeff_eq_zero_of_natDegree_lt hd,sub_zero,coeff_C_mul,hF,mul_one] at he
  exact he.symm

private lemma res_nonsquare {T r : ℚ[X]} {l : ℚ}
    (ht : T.Monic) (hd : T.natDegree=2) (hr : r.natDegree<2)
    (hn : ¬ ∃ t : ℚ,l=t^2) (hdiv : T ∣ r^2-C l) :
    resultant T r = -l := by
  have hne : r^2-C l ≠ 0 := by
    intro h
    apply hn
    exact ⟨r.eval 0, by simpa using (congrArg (eval 0) (sub_eq_zero.mp h)).symm⟩
  obtain ⟨g,hg⟩ := hdiv
  have hg0 : g ≠ 0 := fun e => hne (by rw [hg,e,mul_zero])
  have hn₂ := natDegree_mul ht.ne_zero hg0
  rw [← hg,hd] at hn₂
  have hs := natDegree_sub_le (r^2) (C l)
  rw [hn₂,natDegree_pow,natDegree_C] at hs
  have hr1 : r.natDegree=1 := by omega
  have hg1 : g.natDegree=0 := by omega
  have hl : g.coeff 0 = r.coeff 1 ^ 2 := by
    have he := congrArg (fun P : ℚ[X] => P.coeff 2) hg
    change (r^2-C l).coeff 2 = (T*g).coeff 2 at he
    have hc : T.coeff 2=1 := by rw [← hd,← leadingCoeff,ht.leadingCoeff]
    have h₁ : (r^2).coeff 2 = r.coeff 1 ^ 2 := coeff_pow_of_natDegree_le hr1.le
    have h₂ : (T*g).coeff 2 = T.coeff 2 * g.coeff 0 :=
      coeff_mul_add_eq_of_natDegree_le hd.le hg1.le
    rw [coeff_sub,h₁,coeff_C,ite_eq_right (by decide),sub_zero,h₂,hc,one_mul] at he
    exact he.symm
  have he : C (r.coeff 1^2) * T = C (-l) + r*r := by
    rw [← hl,← eq_C_of_natDegree_eq_zero hg1,mul_comm,← hg,map_neg];ring
  have hres := resultant_add_mul_right r (C (-l)) r 1 2 (by omega) hr1.le
  rw [← he,resultant_C_mul_right,resultant_C_right,resultant_comm r T,
    trim ht hd hr1.le] at hres
  have hc : r.coeff 1 ≠ 0 := by
    rw [← hr1,← leadingCoeff,leadingCoeff_ne_zero]
    intro h; simp [h] at hr1
  apply mul_left_cancel₀ (pow_ne_zero 2 hc)
  norm_num at hres
  simpa only [mul_neg] using hres

private lemma sign_formula {T V A B Y : ℚ[X]} {c l u : ℚ} (hi : Irreducible Fq)
    (ht : T.Monic) (hd : T.natDegree=2) (hV : V = C u * T)
    (hv : V.natDegree ≤ 2) (hfy : T ∣ Fq - Y^2)
    (h : Pair V c A B l) (hn : ¬ ∃ t : ℚ,l=t^2) :
    resultant Fq A = c^3*u^3*resultant T Y*resultant Fq B := by
  obtain ⟨J,hJ⟩ := hfy
  obtain ⟨q,p,hqp⟩ := copF hi ht.ne_zero (by omega)
  have ht1 : T ≠ 1 := by intro e; simp [e] at hd
  let r := (A*q*Y) %ₘ T
  let D := (A*q*Y) /ₘ T
  have hr : r + T * D = A*q*Y := modByMonic_add_div _ _
  have hrdeg : r.natDegree < 2 := (natDegree_modByMonic_lt _ ht ht1).trans_eq hd
  let L := A*p + A*q*J + D*Y
  have hL : A - r*Y = T * L := by
    unfold L
    linear_combination -A*hqp + A*q*hJ - Y*hr
  have hT : T ∣ r^2-C l := by
    refine ⟨q*(r^2*J-L*(r*Y+A)+C c*C u*B^2)+p*(r^2-C l),?_⟩
    have he := h.eqn
    rw [hV] at he
    linear_combination -(r^2-C l)*hqp + q*r^2*hJ - q*(r*Y+A)*hL + q*he
  have hrn := res_nonsquare ht hd hrdeg hn hT
  have hA : resultant T A = -l * resultant T Y := by
    rw [res_congr ht (show T ∣ A-r*Y from ⟨L,hL⟩),res_mul_monic ht,hrn]
  have hN := pair_norm hv h
  rw [hV,resultant_C_mul_left,trim ht hd h.A_deg,hA] at hN
  apply mul_left_cancel₀ h.l_ne
  linear_combination hN

private theorem one_square {V A B A' B' Y : ℚ[X]} {c l l' : ℚ}
    (hi : Irreducible Fq) (hv : V.natDegree ≤ 2) (hfy : V ∣ Fq-Y^2)
    (h : Pair V c A B l) (h' : Pair V (-3*c) A' B' l')
    (htw : Fq ∣ A'*B - twist*A*B') :
    (∃ t : ℚ,l=t^2) ∨ (∃ t : ℚ,l'=t^2) := by
  by_contra! hbad
  have hn : ¬∃ t : ℚ,l=t^2 := by simpa using hbad.1
  have hn' : ¬∃ t : ℚ,l'=t^2 := by simpa using hbad.2
  have hv2 := deg_two hv h hn
  have hv0 : V ≠ 0 := by intro e; simp [e] at hv2
  let u := V.leadingCoeff
  have hu : u ≠ 0 := leadingCoeff_ne_zero.mpr hv0
  let T := C u⁻¹ * V
  have hV : V = C u * T := by
    unfold T
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ hu,map_one,one_mul]
  have ht : T.Monic := by
    rw [Monic,show T = C u⁻¹ * V from rfl,leadingCoeff_mul,leadingCoeff_C]
    exact inv_mul_cancel₀ hu
  have hd : T.natDegree=2 := by
    unfold T
    rw [natDegree_C_mul (inv_ne_zero hu),hv2]
  have hy : T ∣ Fq-Y^2 := dvd_trans (by rw [hV];exact dvd_mul_left _ _) hfy
  have h₁ := sign_formula hi ht hd hV hv hy h hn
  have h₂ := sign_formula hi ht hd hV hv hy h' hn'
  have hh := res_congr monF htw
  rw [res_mul_monic monF,res_mul_monic monF,res_mul_monic monF,res_twist] at hh
  have hr1 := resultant_ne_zero Fq A (copF hi h.A_ne (h.A_deg.trans_lt (by decide)))
  have hr2 := resultant_ne_zero Fq B' (copF hi h'.B_ne (h'.B_deg.trans_lt (by decide)))
  apply mul_ne_zero (mul_ne_zero (by norm_num : (54:ℚ)≠0) hr1) hr2
  linear_combination -hh + resultant Fq B * h₂ + 27*resultant Fq B' * h₁

theorem rationalHalf_of_candidates (h : Candidates) : RationalHalf := by
  intro u b w had hw
  obtain ⟨c,A,B,l,A',B',l',h₁,h₂,h₃⟩ := h.2 u b w had hw
  obtain ⟨Y,J,hj⟩ := had.2.2.2
  rcases one_square (Y:=Y) h.1 (degV u b w) ⟨J,hj⟩ h₁ h₂ h₃ with hs|hs
  · exact ⟨c,A,B,l,h₁,hs⟩
  · exact ⟨-3*c,A',B',l',h₂,hs⟩

#print axioms rationalHalf_of_candidates
end
end JSP546.Sextic
