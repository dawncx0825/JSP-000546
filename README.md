# Perfect powers in products of consecutive terms of a primitive arithmetic progression

[Paper, version 1 (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Rational checks](scripts/verify.py) · [Output](verification.txt)

**Proposed solution of [Erdős Problem 672](https://www.erdosproblems.com/672) / [JSP-000546](https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-0501-0600.md#JSP-000546)**, 15 December 2026. Theorem 1 gives a negative answer for all positive initial terms and differences with gcd one, all lengths at least four and all integer exponents at least two.

The paper applies [OpenAI's absolute spectral height inequality, Theorem 2.1](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L844-L854) to one rational point with flags determined by the progression. Section 2 assigns primes to maximal valuations. Section 3 accounts for the scalar contributions at four unused primes. Section 4 closes the large lengths, starting at 35 for exponents at least three and 101 for squares. Section 1 specifies all classical results used for the remaining cases and the greatest prime divisor estimate.

Run `python3 scripts/verify.py` from this directory with Python 3.9 or later and assertions enabled. The standard library suffices. The script checks the numerical inequalities using exact rational intervals. It does not check the spectral theorem or the proof as a whole. To rebuild the PDF, run `tectonic paper/main.tex`.

## Authorship and review

[dawncx0825](https://github.com/dawncx0825) directed this research and is submitting the argument with extensive assistance from OpenAI Codex in mathematical discovery, internal review, writing and computation. The spectral theorem and local machinery are due to OpenAI. The paper cites the authors responsible for the classical length and prime divisor results. This submission concerns the deduction for primitive progressions. The cited spectral preprint is used as a mathematical result and has not been independently re-proved here. No external acceptance, priority determination or complete Lean verification is claimed.
