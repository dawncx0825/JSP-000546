# Building the Lean proofs

Run the following from this directory with Python 3.9 or later, Git and elan installed.

```sh
python3 fetch_oai.py
python3 fetch_oai.py --check
lake exe cache get
LEAN_NUM_THREADS=2 lake build
lake env lean JSP546/Erdos672.lean
```

The first command downloads the individual Lean modules listed in [oai-lock.json](oai-lock.json) and their upstream license. It checks Git blob IDs before installing each file in the ignored directory `vendor/`. Interrupted downloads can be resumed by running the same command. A local file whose hash disagrees with the lock causes the command to fail without overwriting that file. The check command only reads the local files.

If a checkout of the pinned OpenAI/math revision is already available, replace the first command with `python3 fetch_oai.py --source /path/to/math/lean`. The remaining Lake steps still need the mathlib dependencies and cache or a local build of those dependencies.

The [toolchain](lean-toolchain) selects Lean 4.34.1. The only direct Lake dependency is [mathlib at d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). Keep [lake-manifest.json](lake-manifest.json) with the configuration to pin transitive versions. The cache command is optional and avoids compiling mathlib from scratch. The first full build also compiles the OpenAI sources, which can take considerable time and memory.

The final command elaborates the statement and proof again and reports the axioms of `JSP546.erdos_672`. Compare the output with [axioms.txt](axioms.txt). On systems with shasum, run `shasum -a 256 -c sources.sha256` to check the 232 local sources. For additional kernel replay of the project modules against their imported environments, run `LEAN_NUM_THREADS=1 lake env leanchecker -v JSP546 Erdos672` after building.

## Provenance

* The [OpenAI/math Lean sources](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean) are fetched unchanged under the [Apache License 2.0](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/LICENSE). The 810 locked modules include the spectral, cyclic and Eisenstein-integer arguments and their transitive dependencies. Their only imports outside this set are from Lean and mathlib. The Lake configuration sets `autoImplicit = false` for this library, matching upstream.
* [Erdos672/NoFourSquaresInAP.lean](Erdos672/NoFourSquaresInAP.lean) adapts [Michael Piscitelli’s proof](https://github.com/herakles-dev/erdos672-four-squares-lean/tree/68adec55180c6103ac5511a5c91c84b25a5044f9) to Lean 4.34.1. The file records the changes. Its [license](Erdos672/LICENSE) is included.

Package sources and compiled modules are separate. Lake reads the upstream sources from `vendor/OAI/`, the adapted proof from `Erdos672/`, and the project modules from `JSP546/`. Each module’s compiled object is under `.lake/build/lib/lean/` with the corresponding namespace path. The build does not require precompiled OpenAI objects or a custom `LEAN_PATH`.
