import JSP546.CubeToCurve
import Mathlib.NumberTheory.FLT.Three

namespace JSP546.CubeMap
theorem oriented {d k : ℕ} {f c x : ℕ → ℕ}
    (hk : 6≤k) (hp : ∀ i, 0 < f i) (hc : ∀ i, (f i).Coprime d)
    (hf : ∀ i < k, f i = c i*(x i)^3)
    (he : (∀ i, i+1<k → f i+d=f (i+1)) ∨ (∀ i, i+1<k → f (i+1)+d=f i))
    (h : direct k c = true) : Point := by
  have ht (i : ℕ) (hi : i+3 < k) :
      f i+2*f (i+3)=3*f (i+2) ∧ 2*f i+f (i+3)=3*f (i+1) := by
    rcases he with e|e <;> have := e i (by omega) <;> have := e (i+1) (by omega) <;>
      have := e (i+2) (by omega) <;> simp only [Nat.add_assoc, Nat.reduceAdd] at * <;> omega
  have hx (i : ℕ) (hi : i<k) : 0 < x i := by
    by_contra! h
    have h' := hf i hi
    rw [Nat.eq_zero_of_le_zero h,zero_pow (by decide : 3 ≠ 0),mul_zero] at h'
    exact (hp i).ne' h'
  simp only [direct,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true,
    List.mem_range,ray] at h
  rcases h with (⟨j,hj,⟨⟨h1,h2⟩,h3⟩,h4⟩|⟨⟨h1,h2⟩,h3⟩)|⟨⟨h1,h2⟩,h3⟩
  · have u := hf (j+1) (by omega)
    have v := hf (j+2) (by omega)
    have w := hf (j+3) (by omega)
    have z := hf (j+4) (by omega)
    rw [h1,one_mul] at u
    rw [h2] at v
    rw [h3] at w
    rw [h4] at z
    apply to_curve (u:=x (j+1)) (v:=x (j+2)) (w:=x (j+3)) (hp j) (hc j)
      (pow_pos (hx (j+4) (by omega)) 3)
    rcases he with e|e <;> have := e j (by omega) <;> have := e (j+1) (by omega) <;>
      have := e (j+2) (by omega) <;> have := e (j+3) (by omega) <;> simp only [Nat.add_assoc, Nat.reduceAdd] at * <;> omega
  · have u := hf 0 (by omega)
    have v := hf 2 (by omega)
    have w := hf 3 (by omega)
    rw [h1] at u
    rw [h2] at v
    rw [h3] at w
    have := (ht 0 (by omega)).1
    norm_num at this
    exact (fermatLastTheoremThree (x 0) (x 3) (3*x 2)
      (hx 0 (by omega)).ne' (hx 3 (by omega)).ne'
      (Nat.mul_pos (by decide) (hx 2 (by omega))).ne' (by rw [mul_pow]; omega)).elim
  · have u := hf 0 (by omega)
    have v := hf 1 (by omega)
    have w := hf 3 (by omega)
    rw [h1] at u
    rw [h2] at v
    rw [h3] at w
    have := (ht 0 (by omega)).2
    norm_num at this
    exact (fermatLastTheoremThree (x 0) (x 3) (x 1)
      (hx 0 (by omega)).ne' (hx 3 (by omega)).ne' (hx 1 (by omega)).ne' (by omega)).elim

#print axioms oriented
end JSP546.CubeMap
