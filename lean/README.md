# Erdős Problem 672 in Lean

[Statement and proof](JSP546/Erdos672.lean) · [Build instructions](BUILD.md) · [Axiom report](axioms.txt) · [Local source hashes](sources.sha256)

The target is `JSP546.erdos_672`. For positive natural numbers $a,d$ with $\gcd(a,d)=1$, all $k\ge4$, all $\ell\ge2$ and every natural number $y$, it proves

$$\prod_{i=0}^{k-1}(a+id)\ne y^\ell.$$

The common difference is positive, so indexing by the range counts each member of the progression exactly once. The theorem includes $y=0$ as well. This answers the [existence question](https://www.erdosproblems.com/672) in the negative. There is no size bound, primality condition on the exponent or assumption about the factorization of the product in the statement.

## How to read the proof

This is a second proof of Theorem 1 of the [paper](../paper/main.pdf). The paper uses the general spectral theorem in the December 2026 preprint and classical results for several ranges. Here the spectral input is the [formalized inequality in the Beal development](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal). The formal argument supplies its own reductions for short progressions and for finding sufficiently large prime divisors. It does not assume the preprint or the classical theorems used in Section 1 of the paper.

Write $n=k-1$ and $M=a+nd$. At each prime dividing the product, choose a peak, an index $j$ where the valuation is greatest. The valuations away from the peak cost at most the valuation of $j!(n-j)!$. For the finite sieves we need more precision. [PeakCoeffs](JSP546/PeakCoeffs.lean) determines the valuations modulo the exponent. Away from a peak they are the valuations of the distances to that peak, reduced modulo the exponent. At the peak use the negative of their sum. A prime absent from the product has its own extra index. Primes above $n$ have zero residue everywhere. This gives a finite set of coefficient vectors even before bounding the common difference.

| Range or reduction | Entry points |
| --- | --- |
| $k\ge35$, exponent at least three | [Bertrand](JSP546/Bertrand.lean), [Transfer](JSP546/Transfer.lean), [Gain](JSP546/Gain.lean), [Arch](JSP546/Arch.lean), [Long](JSP546/Long.lean) |
| $k\ge101$, all exponents | [Consecutive](JSP546/Consecutive.lean), [SquareProgression](JSP546/SquareProgression.lean), [Large](JSP546/Large.lean) |
| Even exponent through length 34 | [ThroughEleven](JSP546/ThroughEleven.lean), [TwelveNineteen](JSP546/TwelveNineteen.lean), [Twenty](JSP546/Twenty.lean), [CenterExclusion](JSP546/CenterExclusion.lean) |
| Squares at lengths 35 to 100 | [Capacity](JSP546/Capacity.lean), [SharpProof](JSP546/SharpProof.lean), [SharpSuffix](JSP546/SharpSuffix.lean), [AllEven](JSP546/AllEven.lean) |
| Four terms with prime exponent at least five, five terms with all exponents | [FourHigh](JSP546/FourHigh.lean), [FiveFinal](JSP546/FiveFinal.lean) |
| Limits for odd prime exponents at lengths 10 to 34 | [OddHeight](JSP546/OddHeight.lean), [OddCapacity](JSP546/OddCapacity.lean), [ThirdCheckpoint](JSP546/ThirdCheckpoint.lean) |

The [weighted spectral estimate](docs/Weighted.md) uses position-dependent weights. For example, to handle squares between lengths 35 and 100, [AllEven](JSP546/AllEven.lean) applies five certificates to suffixes of lengths 35, 38, 44, 51 and 66. A prime larger than the full span can occur at only one position. Thus the needed valuation bound transfers to the suffix even if its product is not itself a square.

## The last three alternatives

[ThirdCheckpoint](JSP546/ThirdCheckpoint.lean) turns any solution into one of three explicit alternatives. The final file eliminates them in order.

1. **A point on a sextic.** The four-term cubic case and cubes at lengths 6 to 11 reduce to [a point](JSP546/CubeToCurve.lean) on $y^2=x^6-3x^3+9$ with $x$ even at 2 and $x\notin\{0,2\}$. [SexticFinal](JSP546/SexticFinal.lean) rules this out. See the [descent](docs/SexticDescent.md) for the number field, units and iteration on quadratic polynomials. The curve and progression map come from Bennett, Bruin, Győry and Hajdu, §5.2.
2. **Cubes at lengths 12 to 14.** [CubeWindowData](JSP546/CubeWindowData.lean) projects to positions 3 to 10. The four lists in [CubeWindow](JSP546/CubeWindow.lean) give $17\cdot16\cdot10\cdot15=40{,}800$ possible combinations. Modulo 7, omitting the factor from the 7-row can only enlarge the set of admissible residue pairs, since zero is a cube. This lets [CubeWindowCheck](JSP546/CubeWindowCheck.lean) discard whole groups. The remaining tests use moduli 7, 9 and 13 and a list of 17 slopes. For each admissible slope $(l,r,h)$, [CubePacket](JSP546/CubePacket.lean) and [CubePacketSound](JSP546/CubePacketSound.lean) force the product of 7, 13, 19, 31, 37, 43 and 61 to divide $h(a+3d)+(l-r)d$. [CubeMid](JSP546/CubeMid.lean) proves that this integer is positive and smaller than the product.
3. **Higher prime exponents at lengths 6 to 11.** [HighRange](JSP546/HighRange.lean) bounds the prime by 31. [HighCover](JSP546/HighCover.lean) checks 39 length-exponent pairs. [HighSound](JSP546/HighSound.lean) proves that the survivors have coefficients either all one or given by distances away from one distinguished position. The [six-term sieve](docs/HighDistance.md) then contradicts the height bound via [HighDistance](JSP546/HighDistance.lean).

The finite tables are data. Lean verifies their required properties and proves that the tests cover any hypothetical solution. Reproduction needs no external numerical oracle. See [BUILD.md](BUILD.md) for dependencies and credits, including Michael Piscitelli's four-square argument. The project was directed by [dawncx0825](https://github.com/dawncx0825) with extensive assistance from OpenAI Codex in discovery, implementation and testing.
