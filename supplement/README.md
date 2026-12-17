# A second proof of the negative answer to Erdős Problem 672

Mathematical supplement to JSP-000546 by dawncx0825 with extensive OpenAI Codex assistance. Draft of 17 December 2026.

[Read the supplement](JSP546-supplement.pdf) · [Single-file LaTeX source](JSP546-supplement.tex) · [First paper](https://github.com/dawncx0825/JSP-000546/blob/f099e49fcb2d4271068bc8839af42cb9d3cdacbd/paper/main.pdf) · [Lean proof](https://github.com/dawncx0825/JSP-000546/tree/dd98d13275dcf6375532dc907b1ec586c449e864/lean)

Theorem 1.1 concerns positive coprime initial term and difference, all lengths at least four, all exponents at least two and every natural base. This exposition derives the result using the argument formalized in Lean. The first paper is optional background. The proofs share spectral methods. The supplement uses the spectral inequality from the Beal development and replaces the first paper’s length reductions with arguments for the short cases. Sections 3, 5 and 7 incorporate the project's [technical notes](https://github.com/dawncx0825/JSP-000546/tree/b58a28b7276e8fd635c2f8cbfb987ceeb27322d5/lean/docs).

## Build and cross-check

Run the following in this directory with Tectonic and Python 3.9 or newer. Tectonic may download TeX packages on its first run. The scripts use only the Python standard library, require no network access and fail on a failed assertion. Keep assertions enabled.

```sh
tectonic JSP546-supplement.tex
python3 -I -B bounds.py
python3 -I -B check.py
python3 -I -B profiles.py
python3 -I -B square_check.py
python3 -I -B high_check.py
python3 -I -B sextic.py
```

| Script | Section | Scope |
| --- | --- | --- |
| bounds.py | 2–3 | Logarithm bounds, small prime counts, four tangent estimates and numerical margins |
| check.py | 3, 6 | 17 suffix certificates, 608 intervals plus the small-height tests, cube rows for lengths 4–11, 40,800 window choices and 119 slope–prime tests |
| profiles.py | 4 | All square profiles at lengths 6–20 and the central block for 21–34. Reorders the searches and applies local tests as soon as possible. |
| square_check.py | 4 | 12 simultaneous descent rows and 15 products of forcing primes |
| high_check.py | 5 | Cyclic parameters, 561 choices at lengths 4 and 5, 206,762 peak assignments across 39 pairs and the six-position tests |
| sextic.py | 6–7 | Polynomial identities in the two maps, field arithmetic, generators, unit inverses and initial descent identity |

These are independent implementations of selected calculations. They cannot certify the analytic theorems, deductions from the tests or the entire descent. The underlying Lean proof does not execute these scripts. For the formal verification use the [build instructions](https://github.com/dawncx0825/JSP-000546/blob/dd98d13275dcf6375532dc907b1ec586c449e864/lean/BUILD.md) and [recorded kernel replay and finite-set bridge](https://github.com/dawncx0825/JSP-000546/tree/b58a28b7276e8fd635c2f8cbfb987ceeb27322d5/checks). The replay used Lean's own kernel with cached compiled dependencies. It checks the formal theorem, while this English exposition is a separate draft for mathematical review.
