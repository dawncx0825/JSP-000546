import JSP546.Active
open Finset Real
namespace JSP546.Sharp
noncomputable section

def Loss (n : ℕ) (W : ℕ → ℕ) (p t : ℕ) : ℕ :=
  W t + ∑ i ∈ range (n+1), W i * (i-t+(t-i)).factorization p

def Cert (n N : ℕ) (W D : ℕ → ℕ) : Prop :=
  (∀ i ≤ n, (3*W i+2000)^4*(n^2+4*(2*i-n+(n-2*i))^2) ≤ 4*n^2*3000^4) ∧
  (∀ p ≤ N, Nat.Prime p → ∀ t ≤ n, Loss n W p t ≤ D p) ∧
  (∀ H : ℝ, log 10500 ≤ H → ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
    1000*(2*√(n:ℝ)-2/3)*(H-0.90+x) ≤
      (∑ i ∈ range n, (W (i+1):ℝ)*(H-(1-x)*(log n-log (i+1:ℕ)))) -
      ∑ p ∈ (range (N+1)).filter Nat.Prime, (D p:ℝ)*log p)
end
end JSP546.Sharp
