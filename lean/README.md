# Lean 4 verification of strict stability in fixed dimension

The entry module is [`StrictStability.lean`](StrictStability.lean). Start with [the specification](StrictStability/Problem.lean#L33) and [the conclusion](StrictStability/Assembly.lean#L75):

```lean
StrictStability.not_OP00162 : ¬ StrictStability.OP00162
```

The [paper-to-Lean table](../audit/README.md) links the numbered results to their proofs. The [proof guide](FORMALIZATION.md) follows the construction from finite words through the matrix reduction.

## Build and replay

Run these commands from the repository root with Git and [Elan](https://github.com/leanprover/elan) installed. The [toolchain](../lean-toolchain) selects Lean 4.35.0 and the [manifest](../lake-manifest.json) fixes the dependency revisions, including Mathlib v4.35.0.

```sh
lake exe cache get
lake build
lake env lean audit/Audit.lean
LEAN_NUM_THREADS=2 lake env leanchecker -v StrictStability
```

The last line uses POSIX shell syntax. In PowerShell, set `$env:LEAN_NUM_THREADS = '2'` before running `lake env leanchecker -v StrictStability`.

The [audit](../audit/Audit.lean) prints the definitions of the decision problem, the matrix properties and the completeness predicate. Its `#print axioms` commands report the transitive axiom dependencies of selected results. The [saved output](../audit/axioms.txt) contains 54 reports, each listing `propext`, `Classical.choice` and `Quot.sound`.

`leanchecker` replays each compiled project module in the kernel environment of its imports. The [replay log](../audit/replay.txt) lists the 195 project modules. The [separate build log](../audit/archive-build.txt) records a build from the extracted Lean archive with only `.lake/packages` shared.

## Archives

Run `python package.py` in the repository root with Python 3.11 or later. The three archives appear in `dist/`.

| Archive | Contents and use |
| --- | --- |
| `op00162-review.zip` | The paper and PDF, project, documentation, audit files and packaging script. Use the commands above from the extracted root. |
| `op00162-lean.tar.gz` | The standalone Lean project and `preprint.toml`. The sources sit directly at the archive root, so its Lake configuration omits `srcDir = "lean"`. Use the same cache, build and replay commands. For the separate audit, run `lake env lean /path/to/review/audit/Audit.lean` from the extracted Lean project. |
| `op00162-tex.zip` | Standalone LaTeX source with embedded figures and bibliography. Run pdfLaTeX three times on `main.tex`. |
