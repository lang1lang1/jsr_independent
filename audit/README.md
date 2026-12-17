# From the paper to Lean

[Preprint](../paper/main.pdf) · [LaTeX source](../paper/main.tex) · [Proof guide](../lean/FORMALIZATION.md) · [Replay record](replay.txt) · [Axiom reports](axioms.txt)

## The decision problem

[`OP00162`](../lean/StrictStability/Problem.lean#L33) asks for one partial recursive function on binary inputs. For every positive dimension and every nonempty list of rational matrices of that dimension, it must halt and return `true` exactly when the joint spectral radius is less than one. Entries have a sign, a magnitude and a positive denominator; fractions need not be reduced. The specification places no demand on malformed inputs. [`not_OP00162`](../lean/StrictStability/Assembly.lean#L75) proves the negation.

The first letter of a word acts first. [`tendsto_max_root`](../lean/StrictStability/Radius.lean#L77) identifies the joint spectral radius with the limit of the maximum of the $n$th roots of the Euclidean operator norms of the length-$n$ products. [`stable_iff_switching`](../lean/StrictStability/Switching.lean#L91) relates the strict inequality to convergence to zero for every switching law and every initial vector.

## Numbered statements

Names below omit the prefix `StrictStability.`. The links point to declarations; the [proof guide](../lean/FORMALIZATION.md) describes how their proofs fit together.

| Paper | Lean declarations | What the statement covers |
| --- | --- | --- |
| Theorem 1, structure | [`structural_construction`](../lean/StrictStability/Assembly.lean#L65) · [`Structural`](../lean/StrictStability/Structural.lean) | The full real interval, including zero, the uniform product bound, nilpotence, strict Schur stability of every nonempty product and the exact critical set. |
| Theorem 1, effectiveness | [`Universal.effective_construction`](../lean/StrictStability/EffectiveConstruction.lean#L69) | A primitive recursive map from program indices to serialized rational triples. The order and nilpotence exponent are fixed before the index. |
| Theorem 1, completeness | [`fixed_complete`](../lean/StrictStability/Assembly.lean#L69) | One triple works for all rational endpoints $0<\delta\le 1/2$. |
| Theorem 2 | [`Fold.paperfolding_pairs`](../lean/StrictStability/Assembly.lean#L52) | The signed and strictly positive families at every scale $r=2^{-k}$ with $k\ge 100$. |
| Lemma 3 | [`critical_witness`](../lean/StrictStability/Witness.lean#L75) · [`Pattern.critical_witness`](../lean/StrictStability/PatternWitness.lean#L96) · [`Pattern.critical_of_periods`](../lean/StrictStability/PatternWitness.lean#L124) | Uniform recurrence with the factor bound $D^{-2}$, the version with periodic constraints and the converse. |
| Lemma 4 | [`Fold.Form.Tprod_decimation`](../lean/StrictStability/FoldRealization.lean#L151) | A word of length $2m+1$ reduces to length $m$ with a squared parameter and conjugated form. |
| Lemma 5 | [`Fold.Loss.quartic_period`](../lean/StrictStability/FoldTraces.lean#L81) · [`Fold.Loss.period_all_good`](../lean/StrictStability/FoldPeriod.lean#L129) | The quartic lower bound counts bad windows with multiplicity. The sum vanishes on an all-good period. |
| Remark 6 | [`Fold.nonrecurrent_extremal`](../lean/StrictStability/FoldFlip.lean#L127) · [`Fold.zeroExponent_pairs`](../lean/StrictStability/FoldExponent.lean#L30) | One nonrecurrent sequence outside the paperfoldings is extremal for both pairs. An invariant probability has exponent zero exactly when its support consists of paperfoldings. |
| Lemma 7 | [`Table.prefix_program`](../lean/StrictStability/TableUniformSearch.lean#L138) · [`Table.compile_prefix`](../lean/StrictStability/TableCompiler.lean#L174) | Uniform translations between finite tables and programs recognizing forbidden prefixes. |
| Lemma 8 | [`Reader.reader_lemma`](../lean/StrictStability/RestrictedReader.lean#L73) · [`Reader.enumerateEdges_spec`](../lean/StrictStability/GraphEnumeration.lean#L112) | Both directions of the reading property, graph and track bounds, and a finite enumeration of legal edges. |
| Section 5, spacing | [`Clock.readout_eq_one_iff`](../lean/StrictStability/Clock.lean#L103) · [`Marked.critical_set`](../lean/StrictStability/Marked.lean#L45) | A positive gap $m$ gives readout one exactly at $t=2^{-m}$. Substitution of $m=4^n$ gives the marked critical parameters; the unmarked case gives zero. |
| Section 5, undecidability | [`stable_iff_halts`](../lean/StrictStability/Reduction.lean#L58) · [`not_OP00162`](../lean/StrictStability/Assembly.lean#L75) | The computed pair is strictly stable exactly when the encoded program halts. |

## Where the encodings differ

The paper describes an enumerator for the complement of $S$. In Lean, [`Universal.Accept e n`](../lean/StrictStability/UniversalLanguage.lean#L14) means that program $e$ **does not halt** on $n$. To pass from an enumeration to this convention, wait for $n$ to appear and halt when it does. In both formulations, only positive indices contribute nonzero critical parameters.

The last paragraph of Section 5 pads a binary program by a string of zeros. For the interval result, [`pad`](../lean/StrictStability/CompletenessHard.lean) instead pairs the program code and its input, pairs the result with a free padding coordinate, and adds one. Decoding ignores that coordinate. Increasing it makes $n$ large enough to put $2^{-4^n}$ in the desired interval. The reduction returns the dyadic code $(1,4^n)$, where $(a,b)$ denotes $a/2^b$. The converse [search](../lean/StrictStability/CompletenessSearch.lean) uses rational row sums.

For the unrestricted problem, [the reduction](../lean/StrictStability/Reduction.lean) needs only programs evaluated at zero. Its output is a serialized list of two matrices, not a dyadic code. This distinction accounts for the separate declarations `fixed_complete` and `not_OP00162`.

## Verification record

The [audit script](Audit.lean) prints definitions, checks types and requests the axiom dependencies of 54 declarations. The [record](replay.txt) distinguishes the project build, the build from the extracted Lean archive and kernel replay of the 195 project modules. The kernel checks the formal statements; the table above is a guide for comparing them with the paper. See [replay instructions](../lean/README.md).
