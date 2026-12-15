import JSP546.SexticPair
import JSP546.SexticField
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace JSP546.Sextic
open Polynomial
noncomputable section

private lemma formF : Fq = X^6-C 3*X^3+C 9 := by simp [Fq,F,map_ofNat]
private lemma formP : Pq = X^6-C 3*X^3+C 3 := by simp [Pq,P,map_ofNat]
private lemma degF : Fq.natDegree = 6 := by rw [formF]; compute_degree!
private lemma degP : Pq.natDegree = 6 := by rw [formP]; compute_degree!
private lemma monF : Fq.Monic := by
  rw [Monic,leadingCoeff,degF,formF]
  norm_num [coeff_X_pow,coeff_C_mul_X_pow,coeff_C]
private lemma valF : aeval α Fq = 0 := by
  rw [Fq]
  exact (aeval_map_algebraMap ℚ α F).trans Fα

private lemma deg_ge {g : ℚ[X]} (hg : g≠0) (h : aeval α g = 0) : 6 ≤ g.natDegree := by
  have hd : Pq ∣ g.comp (X^2) := by
    apply (AdjoinRoot.mk_eq_zero (f:=Pq)).mp
    rw [← AdjoinRoot.aeval_eq,aeval_comp,map_pow,aeval_X]
    exact h
  have hdn : Pq.comp (-X) ∣ g.comp (X^2) := by
    obtain ⟨v,hv⟩ := hd
    refine ⟨v.comp (-X),?_⟩
    rw [← mul_comp,← hv,comp_assoc,pow_comp,X_comp,neg_sq]
  have hpn : Pq.comp (-X) = Pq + C 6*X^3 := by
    rw [formP];simp [sub_comp,mul_comp,pow_comp,map_ofNat];ring
  have hc : IsCoprime Pq (Pq.comp (-X)) := by
    rw [Irreducible.coprime_iff_not_dvd Pqirred,hpn]
    intro e
    have he := dvd_sub e (dvd_refl Pq)
    rw [add_sub_cancel_left] at he
    have hdeg := natDegree_le_of_dvd he (by simp)
    rw [degP,natDegree_C_mul (by norm_num),natDegree_X_pow] at hdeg
    omega
  have h₀ : g.comp (X^2) ≠ 0 := by
    intro e
    obtain e|⟨_,h₁⟩ := comp_eq_zero_iff.mp e
    · exact hg e
    have h₂ := congrArg natDegree h₁
    rw [natDegree_C,natDegree_X_pow] at h₂
    omega
  have h₁ := natDegree_le_of_dvd (hc.mul_dvd hd hdn) h₀
  have h₂ : Pq.comp (-X) ≠ 0 := by
    intro e
    have h₃ := congrArg natDegree e
    rw [natDegree_zero,natDegree_comp,degP,natDegree_neg,natDegree_X] at h₃
    omega
  rw [natDegree_mul Pqirred.ne_zero h₂,natDegree_comp,natDegree_comp,natDegree_neg,
    natDegree_X,natDegree_X_pow,degP] at h₁
  omega

private lemma minF : minpoly ℚ α = Fq := by
  have hi : IsIntegral ℚ α := ⟨Fq,monF,valF⟩
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) monF (minpoly.dvd _ _ valF)
  rw [degF]
  exact deg_ge (minpoly.ne_zero hi) (minpoly.aeval _ _)

theorem Fq_irreducible : Irreducible Fq := by
  rw [← minF]
  exact minpoly.irreducible (show IsIntegral ℚ α from ⟨Fq,monF,valF⟩)

private lemma divF {g : ℚ[X]} (h : aeval α g = 0) : Fq ∣ g := by
  rw [← minF]
  exact minpoly.dvd _ _ h

private lemma interpolation (r : K) (hr : r ≠ 0) :
    ∃ A B : ℚ[X], A ≠ 0 ∧ B ≠ 0 ∧ A.natDegree ≤ 3 ∧ B.natDegree ≤ 2 ∧
      aeval α A = r * aeval α B := by
  let L : (degreeLT ℚ 4 × degreeLT ℚ 3) →ₗ[ℚ] K :=
    { toFun := fun ab => aeval α ab.1.val - r * aeval α ab.2.val
      map_add' := by intro a b; simp;ring
      map_smul' := by intro c a; simp [Algebra.smul_def];ring }
  let b := degreeLT.basisProd ℚ 4 3
  let := Module.Finite.of_basis b
  let := Module.Finite.of_basis (AdjoinRoot.powerBasis Pqirred.ne_zero).basis
  have h1 : Module.finrank ℚ K = 6 := by
    rw [(AdjoinRoot.powerBasis Pqirred.ne_zero).finrank,AdjoinRoot.powerBasis_dim,degP]
  have h2 : Module.finrank ℚ (degreeLT ℚ 4 × degreeLT ℚ 3) = 7 := by
    rw [Module.finrank_eq_card_basis b]
    simp
  obtain ⟨⟨A,B⟩,hab,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f:=L) (by rw [h1,h2];decide))
  change aeval α A.val - r * aeval α B.val = 0 at hab
  have he := sub_eq_zero.mp hab
  have hA : A.val.natDegree ≤ 3 := by
    by_cases e : A.val=0
    · simp [e]
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt e).mpr (mem_degreeLT.mp A.property))
  have hB : B.val.natDegree ≤ 2 := by
    by_cases e : B.val=0
    · simp [e]
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt e).mpr (mem_degreeLT.mp B.property))
  have ha : A.val ≠ 0 := by
    intro e
    have h := (mul_eq_zero.mp (he.symm.trans (by rw [e,map_zero]))).resolve_left hr
    have hb : B.val = 0 := by_contra fun hh => by have := deg_ge hh h; omega
    exact hne (Prod.ext (Subtype.ext e) (Subtype.ext hb))
  have hb : B.val ≠ 0 := by
    intro e
    rw [e,map_zero,mul_zero] at he
    have := deg_ge ha he
    omega
  exact ⟨_,_,ha,hb,hA,hB,he⟩

private lemma shapeV {u b w : ℤ} (hb : ¬ 2 ∣ b) :
    1 ≤ (Uq u b w).natDegree ∧ (Uq u b w).natDegree ≤ 2 ∧ Squarefree (Uq u b w) := by
  have hb0 : b ≠ 0 := by intro h; exact hb (h.symm ▸ dvd_zero _)
  have eV : Uq u b w = C (u:ℚ)*X^2+C (b:ℚ)*X+C (w:ℚ) := by simp [Uq,U]
  refine ⟨le_natDegree_of_ne_zero ?_,?_,Polynomial.Separable.squarefree ?_⟩
  · rw [eV]
    rw [coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
    norm_num [hb0]
  · rw [eV];compute_degree!
  have hd : b^2-4*u*w ≠ 0 := by
    intro he
    apply hb
    apply Int.prime_two.dvd_of_dvd_pow (n:=2)
    rw [sub_eq_zero.mp he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : (2:ℤ)∣4) _) _
  let D : ℚ := (b:ℚ)^2-4*u*w
  have hD : D ≠ 0 := by unfold D; exact_mod_cast hd
  let V := Uq u b w
  have he : -4*C (u:ℚ)*V + derivative V * derivative V = C D := by
    unfold V D
    rw [eV]
    simp only [derivative_add,derivative_mul,derivative_X,derivative_pow,
      derivative_C,map_sub,map_mul,map_pow,map_ofNat]
    norm_num [map_ofNat]
    ring
  refine ⟨C D⁻¹*(-4*C (u:ℚ)),C D⁻¹*derivative V,?_⟩
  change C D⁻¹*(-4*C (u:ℚ))*V+C D⁻¹*derivative V*derivative V=1
  rw [mul_assoc (C D⁻¹),mul_assoc (C D⁻¹) (derivative V),← mul_add,he,← map_mul,inv_mul_cancel₀ hD,map_one]

private lemma no_square {V : ℚ[X]} {c : ℚ} (hs : Squarefree V)
    (hv : 1≤V.natDegree) (hc : c≠0) (A B : ℚ[X]) (ha : A≠0)
    (he : A^2=C c*V*B^2) : False := by
  induction A using WellFounded.induction (measure natDegree).wf generalizing B with
  | h A ih =>
    have hV : V ≠ 0 := by intro e; simp [e] at hv
    have hd : V ∣ A^2 := by
      rw [he]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    obtain ⟨J,hj⟩ := (hs.dvd_pow_iff_dvd (by decide : 2≠0)).mp hd
    have hj0 : J ≠ 0 := fun e => ha (by rw [hj,e,mul_zero])
    have hle : J.natDegree < A.natDegree := by rw [hj,natDegree_mul hV hj0];omega
    have hh : V*J^2 = C c*B^2 := by
      apply mul_left_cancel₀ hV
      rw [hj] at he
      linear_combination he
    have hb : V ∣ B^2 := by
      refine ⟨C c⁻¹*J^2,?_⟩
      rw [← mul_assoc,mul_comm V,mul_assoc,hh,← mul_assoc,← map_mul,inv_mul_cancel₀ hc,
        map_one,one_mul]
    obtain ⟨I,hi⟩ := (hs.dvd_pow_iff_dvd (by decide : 2≠0)).mp hb
    apply ih J hle I hj0
    apply mul_left_cancel₀ hV
    rw [hi] at hh
    linear_combination hh

private lemma make_pair {V : ℚ[X]} {r : K} {c : ℚ}
    (hv : 1≤V.natDegree) (hv' : V.natDegree≤2) (hs : Squarefree V)
    (hc : c≠0) (hr : r^2=algebraMap ℚ K c*aeval α V) :
    ∃ (A B : ℚ[X]) (l : ℚ), Pair V c A B l ∧ aeval α A = r*aeval α B := by
  have hv0 : V ≠ 0 := by intro e;simp [e] at hv
  have he : aeval α V ≠ 0 := fun e => by have := deg_ge hv0 e;omega
  have hr0 : r≠0 := by
    intro e
    rw [e,zero_pow (by decide : 2≠0)] at hr
    exact (mul_ne_zero ((_root_.map_ne_zero (algebraMap ℚ K)).mpr hc) he) hr.symm
  obtain ⟨A,B,ha,hb,had,hbd,h⟩ := interpolation r hr0
  let G := A^2-C c*V*B^2
  have hg : aeval α G = 0 := by
    simp only [G,map_sub,map_mul,map_pow,aeval_C,h,mul_pow,hr,sub_self]
  have hg0 : G ≠ 0 := fun e => no_square hs hv hc A B ha (sub_eq_zero.mp e)
  have hd : G.natDegree≤6 := by
    apply (natDegree_sub_le _ _).trans
    refine max_le (natDegree_pow_le_of_le 2 had) (natDegree_mul_le.trans ?_)
    rw [natDegree_C_mul hc,natDegree_pow]
    omega
  obtain ⟨J,hj⟩ := divF hg
  have hj0 : J ≠ 0 := fun e => hg0 (by rw [hj,e,mul_zero])
  rw [hj,natDegree_mul monF.ne_zero hj0,degF] at hd
  have hJC := eq_C_of_natDegree_le_zero (show J.natDegree≤0 by omega)
  refine ⟨A,B,J.coeff 0,⟨hc,?_,ha,hb,had,hbd,?_⟩,h⟩
  · intro e; exact hj0 (hJC.trans (by rw [e,map_zero]))
  · rw [← hJC,mul_comm J Fq];exact hj


private lemma valTwist : (aeval α twist)^2 = -(3:K) := by
  have he := valF
  rw [formF] at he
  simp only [map_add,map_sub,map_mul,map_pow,map_one,aeval_C,aeval_X,map_ofNat] at he
  simp only [twist,map_sub,map_mul,map_pow,map_one,aeval_C,aeval_X,map_ofNat,map_div₀]
  linear_combination (4/9:K)*he

theorem candidates_of_split (h : Split) : Candidates := by
  refine ⟨Fq_irreducible,?_⟩
  intro u b w had hw
  obtain ⟨r,c,hc,hr⟩ := h u b w had hw
  have he : aeval α (Uq u b w) = aeval α (U u b w) := aeval_map_algebraMap ℚ α _
  rw [← he] at hr
  obtain ⟨hv,hv',hs⟩ := shapeV (u:=u) (w:=w) had.2.1
  obtain ⟨A,B,l,hp,hA⟩ := make_pair hv hv' hs hc hr
  have ht : (aeval α twist * r)^2=algebraMap ℚ K (-3*c)*aeval α (Uq u b w) := by
    rw [mul_pow,valTwist,hr,map_mul,map_neg,map_ofNat,mul_assoc]
  obtain ⟨A',B',l',hp',hA'⟩ := make_pair hv hv' hs (by exact mul_ne_zero (by norm_num) hc) ht
  refine ⟨c,A,B,l,A',B',l',hp,hp',divF ?_⟩
  rw [map_sub,map_mul,map_mul,map_mul,hA,hA']
  ring

#print axioms candidates_of_split
end
end JSP546.Sextic
