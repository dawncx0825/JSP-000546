import JSP546.SexticField
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Analysis.Real.Pi.Bounds

/-! The sextic power basis and a bound for the field discriminant. -/
namespace JSP546.Sextic
open Polynomial NumberField Module NumberField.InfinitePlace
noncomputable section
set_option maxHeartbeats 900000

theorem monicQ : Pq.Monic := Pmonic.map _

def pb : PowerBasis ℚ K := AdjoinRoot.powerBasis monicQ.ne_zero

theorem pb_gen : pb.gen = β := rfl
theorem pb_dim : pb.dim = 6 := by
  rw [pb,AdjoinRoot.powerBasis_dim,Pq,Pmonic.natDegree_map,Pdeg]

theorem degreeK : finrank ℚ K = 6 := pb.finrank.trans pb_dim

theorem βpoly : minpoly ℚ pb.gen = Pq :=
  AdjoinRoot.minpoly_powerBasis_gen_of_monic monicQ

theorem βrel : β^6-3*β^3+3=0 := by
  simpa only [P,map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C,map_ofNat] using Pβ

theorem βnorm : Algebra.norm ℚ β = 3 := by
  rw [← pb_gen, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,βpoly,pb_dim]
  norm_num [Pq,P,coeff_add,coeff_sub,coeff_X_pow,coeff_C_mul_X_pow]

theorem realK : nrRealPlaces K = 0 := by
  classical
  refine (@Fintype.card_eq_zero_iff _ (_)).2 ⟨fun ⟨w,hw⟩ => ?_⟩
  let f := embedding_of_isReal hw
  have h := congrArg f βrel
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero] at h
  nlinarith [sq_nonneg (2*(f β)^3-3)]

theorem complexK : nrComplexPlaces K = 3 := by
  have h := card_add_two_mul_card_eq_rank K
  rw [realK,degreeK] at h
  omega

theorem pb_discr_sq : (Algebra.discr ℚ pb.basis)^2 = 3^22 := by
  have hd : aeval β Pq.derivative = 3*β^2*(2*β^3-3) := by
    simp [Pq,P,derivative_X_pow]
    norm_num [map_ofNat]
    ring
  have hs : (2*β^3-3)^2 = -(3:K) := by linear_combination 4*βrel
  have h3 : Algebra.norm ℚ (3:K) = 3^6 := by
    simpa [degreeK] using
      Algebra.norm_natCast (S:=K) ℚ 3
  have hn : (Algebra.norm ℚ (2*β^3-3))^2 = 3^6 := by
    rw [← map_pow,hs,show -(3:K) = algebraMap ℚ K (-3) by norm_num,
      Algebra.norm_algebraMap,degreeK]
    norm_num
  rw [Algebra.discr_powerBasis_eq_norm,βpoly,degreeK,pb_gen,hd,map_mul,map_mul,
    map_pow,βnorm,h3,mul_pow,mul_pow,hn]
  norm_num

theorem discr_divides : (discr K)^2 ∣ (3:ℤ)^22 := by
  classical
  let b := integralBasis K
  let c := pb.basis.reindex (pb.basis.indexEquiv b)
  have hi : ∀ i j, IsIntegral ℤ (b.toMatrix c i j) := by
    intro i j
    let k := (pb.basis.indexEquiv b).symm j
    have h : c j = algebraMap (𝓞 K) K (beta^k.val) := by
      rw [show c j = pb.basis k from Basis.reindex_apply ..]
      rw [pb.basis_eq_pow,pb_gen,map_pow]
      rfl
    rw [Basis.toMatrix_apply,h]
    unfold b
    rw [integralBasis_repr_apply]
    exact isIntegral_algebraMap
  have hh : IsIntegral ℤ (b.toMatrix c).det := IsIntegral.det hi
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hh
  have he : Algebra.discr ℚ pb.basis = (r:ℚ)^2 * (discr K:ℚ) := by
    have hc : Algebra.discr ℚ c = (r:ℚ)^2 * (discr K:ℚ) := by
      rw [← b.toMatrix_map_vecMul c, Algebra.discr_of_matrix_vecMul, ←hr,coe_discr]
      rfl
    simpa only [c,Basis.coe_reindex,Algebra.discr_reindex] using hc
  refine ⟨r^4,?_⟩
  apply Int.cast_injective (α:=ℚ)
  simp only [Int.cast_pow,Int.cast_ofNat,Int.cast_mul]
  rw [←pb_discr_sq,he]
  ring

#print axioms discr_divides
end
end JSP546.Sextic
