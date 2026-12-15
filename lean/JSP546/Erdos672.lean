import JSP546.ThirdCheckpoint
import JSP546.SexticFinal
import JSP546.CubeMid
import JSP546.HighRange
import JSP546.HighCover
import JSP546.HighSound

/-!
# Erdős problem 672

The product of k ≥ 4 positive terms of a primitive arithmetic progression
with positive common difference cannot be an l-th power for any l ≥ 2.
-/

namespace JSP546
open Finset

theorem erdos_672 {a d k l : ℕ} (ha : 0 < a) (hd : 0 < d) (hc : Nat.gcd a d = 1)
    (hk : 4 ≤ k) (hl : 2 ≤ l) (y : ℕ) :
    ∏ i ∈ range k, (a + i*d) ≠ y^l := by
  intro eq
  rcases third_checkpoint ha hd hc hk hl eq with h|⟨h12,h14,z,hz⟩|⟨h6,h11,p,z,hp,h5,_,hs,hz⟩
  · exact Sextic.no_point h
  · exact CubeMap.cube_mid ha hd hc h12 h14 hz
  · have hb : block a d (k-1) = z^p := by
      unfold block
      rwa [Nat.sub_add_cancel (by omega : 1≤k)]
    obtain ⟨h31,hm⟩ := High.bounds ha hd hc h6 h11 h5 hp hs hb
    exact High.eliminate ha hd hc h6 h11 h5 hp h31 hm hz (High.cover h6 h11 hp h5 h31 hs)

#print axioms erdos_672
end JSP546
