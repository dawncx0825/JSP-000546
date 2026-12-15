import JSP546.SharpDef
open Finset Real JSP546.Sharp
namespace JSP546.OddSharp
noncomputable section

def Cert (n N : ℕ) (W D : ℕ → ℕ) (H₀ : ℝ) : Prop :=
  (∀ i ≤ n, 27^2*(3*W i+2000)^4*(n^2+4*(2*i-n+(n-2*i))^2) ≤ 4*n^2*3000^4*32^2) ∧
  (∀ p ≤ N, Nat.Prime p → ∀ t ≤ n, Loss n W p t ≤ D p) ∧
  (∀ H : ℝ, H₀ ≤ H → ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
    1000*(2*√(n:ℝ)-2/3)*(H-0.77+x) ≤
      (∑ i ∈ range n, (W (i+1):ℝ)*(H-(1-x)*(log n-log (i+1:ℕ)))) -
      ∑ p ∈ (range (N+1)).filter Nat.Prime, (D p:ℝ)*log p)
end
end JSP546.OddSharp
