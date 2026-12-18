# Strict Stability of Two Nonnegative Rational Matrices in Fixed Dimension

**Zecheng Li** · China University of Geosciences (Beijing) · [li_zecheng@email.cugb.edu.cn](mailto:li_zecheng@email.cugb.edu.cn)

**Preprint** · [Zenodo](https://zenodo.org/records/25365620) · 18 December 2026 · [DOI 10.5281/zenodo.25365620](https://doi.org/10.5281/zenodo.25365620)

[PDF](paper/main.pdf) · [LaTeX](paper/main.tex) · [中文导读](README.zh-CN.md) · [Paper to Lean](audit/README.md) · [Verification record](audit/replay.txt)

Can an algorithm decide whether a finite list of rational matrices has joint spectral radius strictly less than one? The answer to [OP-00162](https://clopen.solutions/OP-00162/) is **no**. Theorem 1 fixes three rational matrices $A,B,C$. The only input is a positive dyadic number $t\le 1/2$. Both $A$ and $B+tC$ are nonnegative and nilpotent. Every periodic switching law is stable, yet no algorithm decides whether **all** switching laws are stable.

## The formal statement

| Question | Lean declaration |
| --- | --- |
| What must a decision procedure do on a legal input? | [`StrictStability.OP00162`](lean/StrictStability/Problem.lean#L33) |
| Why can no such procedure exist? | [`StrictStability.not_OP00162`](lean/StrictStability/Assembly.lean#L75) |
| How does the spectral condition relate to switching? | [`StrictStability.stable_iff_switching`](lean/StrictStability/Switching.lean#L91) |

The [manifest](preprint.toml) identifies the formal claim. The [proof guide](lean/FORMALIZATION.md) follows the five mathematical sections of the paper. [Section 6](audit/README.md) connects each numbered statement to the corresponding Lean declarations.

## Encoding a computation in one parameter

For each co-enumerable set $S$ of positive integers, the construction gives a triple whose joint spectral radius is at most one throughout the interval. Equality holds precisely at

$$
\{t\in[0,1/2]:\widehat\rho(A,B+tC)=1\}=\{0\}\cup\{2^{-4^n}:n\in S\}.
$$

A table records a computation. A paperfolding sequence reads the table so that the first marked level $n$ produces one mark every $4^n$ steps. A five-dimensional linear map tests whether the gap $m$ satisfies $t=2^{-m}$. Taking $S$ to encode nonhalting makes strict stability $\Sigma^0_1$-complete on the positive dyadics in **every** rational interval $(0,\delta]$ with $0<\delta\le 1/2$, for the same triple.

Theorem 2 gives a rational pair of order 126 and a strictly positive rational pair of order 1764. Both have joint spectral radius one, but every nonempty product has spectral radius less than one. Their recurrent extremal sequences are exactly the paperfoldings.

| Part of the proof | Lean sources |
| --- | --- |
| The two paperfolding pairs | [Recognition](lean/StrictStability/SignedRecognition.lean) · [Positive pair](lean/StrictStability/PositiveRadius.lean) · [Both pairs](lean/StrictStability/Assembly.lean#L52) |
| Computing with local rules | [Prefix search](lean/StrictStability/TableUniformSearch.lean) · [Table compiler](lean/StrictStability/TableCompiler.lean) |
| Reading the table | [Reader lemma](lean/StrictStability/RestrictedReader.lean#L73) · [Edge enumeration](lean/StrictStability/GraphEnumeration.lean) |
| Testing the gaps | [Clock](lean/StrictStability/Clock.lean#L103) · [Critical set](lean/StrictStability/Marked.lean#L45) |
| Fixing the dimension and the triple | [Effective construction](lean/StrictStability/EffectiveConstruction.lean#L69) · [Completeness](lean/StrictStability/Assembly.lean#L69) |

## Reproduce the verification

The [source snapshot `e474b5c`](https://github.com/lang1lang1/jsr_independent/tree/e474b5cd48e00cbbf39df7e2f68a68cb203cb7cb) contains the PDF deposited on Zenodo and the corresponding Lean proofs. Install Git and [Elan](https://github.com/leanprover/elan). From the repository root, run:

```sh
lake exe cache get
lake build
lake env lean audit/Audit.lean
LEAN_NUM_THREADS=2 lake env leanchecker -v StrictStability
```

Lean and Mathlib are pinned to 4.35.0. The [recorded replay](audit/replay.txt) covers 195 project modules. The [54 axiom reports](audit/axioms.txt) list only `propext`, `Classical.choice` and `Quot.sound`. See the [Lean instructions](lean/README.md) for the scope of the checks and the archive layout.

## Build the preprint

Run this command three times in [paper/](paper/) to resolve cross-references. The figures and bibliography are part of the source.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
```

Run `python package.py` at the repository root with Python 3.11 or later to create the Lean, LaTeX and review archives in `dist/`.
