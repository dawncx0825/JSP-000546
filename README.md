# Perfect powers in products of consecutive terms of a primitive arithmetic progression

[Paper, version 1 (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Rational checks](scripts/verify.py) · [Output](verification.txt)

**Proposed solution of [Erdős Problem 672](https://www.erdosproblems.com/672) / [JSP-000546](https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-0501-0600.md#JSP-000546)**, 15 December 2026. Theorem 1 gives a negative answer for all positive initial terms and differences with gcd one, all lengths at least four and all integer exponents at least two.

The paper applies [OpenAI's absolute spectral height inequality, Theorem 2.1](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L844-L854) to one rational point with flags determined by the progression. Section 2 assigns primes to maximal valuations. Section 3 accounts for the scalar contributions at four unused primes. Section 4 closes the large lengths, starting at 35 for exponents at least three and 101 for squares. Section 1 specifies all classical results used for the remaining cases and the greatest prime divisor estimate.

Run `python3 scripts/verify.py` from this directory with Python 3.9 or later and assertions enabled. The standard library suffices. The script checks the numerical inequalities using exact rational intervals. It does not check the spectral theorem or the proof as a whole. To rebuild the PDF, run `tectonic paper/main.tex`.

## A second proof in mathematical form

[Supplement, 17 December 2026 (PDF)](supplement/JSP546-supplement.pdf) · [LaTeX source](supplement/JSP546-supplement.tex) · [Arithmetic checks and instructions](supplement/README.md)

The supplement presents the argument formalized in Lean. Theorem 1.1 covers the same range as Theorem 1 of the first paper. Section 1 gives a table of cases. Sections 2–3 derive the height bounds, Sections 4–6 treat short progressions, and Section 7 gives the descent on the sextic. The six Python scripts reproduce selected computations independently of the Lean build.

## Lean proof of the full statement

[Proof guide](lean/README.md) · [Main theorem](lean/JSP546/Erdos672.lean) · [Build](lean/BUILD.md) · [Axiom report](lean/axioms.txt) · [Additional checks](checks/README.md)

On 16 December 2026 (UTC+8), Lean 4.34.1 checked `JSP546.erdos_672` for all lengths and exponents in the question. It depends only on `propext`, `Classical.choice` and `Quot.sound`. This second proof uses the formalized Beal spectral inequality in OpenAI/math and proves its own short-length results. It establishes the paper’s conclusion by a different route. The local compilation used cached dependencies. The [source package](lean/) pins the inputs for a separate build.

We also [replayed the proof from an empty Lean kernel environment](checks/README.md#kernel-replay-from-an-empty-environment), checking 124,583 reachable declarations. The [finite-set formulation](checks/Answer.lean) gives the negative answer to the question as posed in Formal Conjectures. Both checks refer to [the original proof commit](https://github.com/dawncx0825/JSP-000546/tree/dd98d13275dcf6375532dc907b1ec586c449e864/lean).

## Authorship and review

[dawncx0825](https://github.com/dawncx0825) directed this research and is submitting the argument with extensive assistance from OpenAI Codex in mathematical discovery, internal review, writing and computation. The spectral theorem and local machinery are due to OpenAI. The paper cites the authors responsible for the classical length and prime divisor results. This submission concerns the deduction for primitive progressions. The cited spectral preprint is used as a mathematical result and has not been independently re-proved here. The Lean proof was developed under the same direction with extensive OpenAI Codex assistance. It uses OpenAI/math, mathlib and an adaptation of Michael Piscitelli’s proof for four squares, with [provenance and licenses](lean/BUILD.md#provenance). The formal proof covers the full original problem. External review and priority determination remain open.
