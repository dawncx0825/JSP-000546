# Additional checks for Erdős 672

These checks concern the [proof submitted at dd98d13](https://github.com/dawncx0825/JSP-000546/tree/dd98d13275dcf6375532dc907b1ec586c449e864/lean). They are separate from the 232 Lean files used to prove `JSP546.erdos_672`. The declaration and all 232 sources are unchanged. Run the optional commands below from the `lean/` directory after [building](../lean/BUILD.md).

## The finite-set statement

The [Formal Conjectures question](https://github.com/google-deepmind/formal-conjectures/blob/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/ErdosProblems/672.lean#L31-L44) asks whether there exists a pair of admissible parameters for which the universal assertion fails. The answer is **no**. The theorem `Erdos672.negative_answer` in [Answer.lean](Answer.lean) proves the negation of that existential proposition, with the bounded quantifiers expanded. Positive common difference makes the index map injective, so the product over the image agrees with the product over the range.

```sh
lake env python3 ../checks/ap.py
```

[The script](ap.py) fetches only the [upstream definition of arithmetic progression](https://github.com/google-deepmind/formal-conjectures/blob/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean#L44-L45). It checks the SHA-256 digest, compiles the unmodified module and checks the proof in a temporary directory. The problem file containing the unanswered question is never imported. For an offline run, append `--source /path/to/Basic.lean` with the same upstream file.

The local check on Lean 4.34.1 reported

```text
'Erdos672.all_lengths' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos672.negative_answer' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Rechecking the submitted sources

A separate local audit compared the import headers parsed from 232 project files and 810 locked OpenAI/math modules with the ordered imports in their compiled objects. All 1,042 matched. In an isolated directory with pinned dependency objects, we recompiled the entry point and four modules selected by timestamp checks (`CenterCore`, `CenterCases`, `Eight`, `HighDistance`). Each of these five compiled objects matched the original byte for byte. The other 1,037 objects came from existing caches. A full cold Lake build remains a separate check.

## Kernel replay from an empty environment

```sh
LEAN_NUM_THREADS=1 lake env lean -j1 -s 65536 --run ../checks/Fresh.lean JSP546.Erdos672 JSP546.erdos_672
```

[Fresh.lean](Fresh.lean) uses the compiled modules as a source of declarations. It follows the constants in each type and proof or definition, including opaque bodies, mutual inductive blocks and quotient primitives. It rejects unsafe or partial declarations and any axiom outside `propext`, `Classical.choice` and `Quot.sound`.

The script creates a new kernel environment with `mkEmptyEnvironment 0`. It submits the selected declarations to Lean 4.34.1's `Kernel.Environment.replay` in batches, starting with the dependencies and ending with the project modules. For this proof, each batch has its dependencies in earlier batches or within the same batch. The script checks that the resulting environment contains every selected name and that the final theorem has the same universe parameters, type and proof term. The program fails if the order does not suffice or the kernel rejects a declaration.

Each progress line records the **start** of a batch. Only the final `PASS` line signals completion. This check uses Lean's own kernel. It concerns the declarations reachable from the stated theorem. It does not certify the correctness of a separate implementation, every declaration in imported libraries or the text of the paper.

[Recorded replay](fresh.log) for the proof at `dd98d13275dcf6375532dc907b1ec586c449e864` on 16 December 2026 (UTC+8) ended with

```text
PASS JSP546.erdos_672 from empty kernel environment with 124583 constants
```

The check reached declarations from 230 local modules. Two additional files, `CubeRay` and `SexticClose`, are present in the import graph but have no declarations used by the final theorem. The reachable axioms were `Quot.sound`, `Classical.choice` and `propext`. The numbers in brackets in the log are readings of a monotonic millisecond clock.
