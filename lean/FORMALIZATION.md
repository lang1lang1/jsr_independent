# Proof guide: strict stability in fixed dimension

[Paper](../paper/main.pdf) | [Numbered statements](../audit/README.md) | [Lean entry point](StrictStability.lean) | [Replay instructions](README.md)

## Main results

The declarations below are in the `StrictStability` namespace. [Assembly.lean](StrictStability/Assembly.lean) brings together the two theorems of the paper and the reduction to OP-00162.

**Theorem 1.** For every co-enumerable set $S$ of positive integers, `structural_construction` gives a rational triple $A,B,C$ and an integer $h>0$. For every real $t\in[0,1/2]$, the matrices $A$ and $B+tC$ are entrywise nonnegative and satisfy $A^h=(B+tC)^2=0$. One bound works for all products and all such $t$. Every nonempty product has spectral radius strictly less than one. The [structural predicate](StrictStability/Structural.lean) bounds the joint spectral radius by one and specifies exactly where equality holds:

$$
\{t\in[0,1/2]:\widehat\rho(A,B+tC)=1\}=\{0\}\cup\{2^{-4^n}:n\in S,\ n>0\}.
$$

Two quantifier choices matter here:

- [Universal.effective_construction](StrictStability/EffectiveConstruction.lean) fixes the dimension and $h$ independently of the program index $e$. The program halts on the complement of $S$. A primitive recursive function of $e$ writes the entries of the three matrices as fractions with positive denominators.
- `fixed_complete` fixes **one triple** before choosing any rational $0<\delta\le 1/2$. On positive dyadics in $(0,\delta]$, strict stability is $\Sigma^0_1$-complete: it is recursively enumerable, and every recursively enumerable subset of $\mathbb N$ reduces to it by a computable many-one reduction.

**Theorem 2.** `Fold.paperfolding_pairs` gives two rational pairs at every scale $r=2^{-k}$ with $k\ge100$. The [order-126 pair](StrictStability/SignedRecognition.lean) and the [strictly positive order-1764 pair](StrictStability/PositiveRadius.lean) have positive determinants, bounded products and joint spectral radius one. Every nonempty product is strictly Schur. For each pair, the recurrent extremal sequences are exactly the paperfoldings, and one positive lower bound works for every finite factor of every paperfolding. The respective common denominators are [$2^{35k}$](StrictStability/SignedDenominator.lean) and [$1764\cdot 2^{45k+1}$](StrictStability/PositiveDenominator.lean).

## Reading the proof alongside the paper

### 1. The decision problem

[Problem.lean](StrictStability/Problem.lean) requires a partial recursive procedure to halt and give the correct Boolean on every legal input. A legal list is nonempty, with a common positive dimension. [Binary.lean](StrictStability/Binary.lean) uses canonical binary numerals for the dimension, magnitudes and positive denominators, with a separate sign bit. Fractions may be unreduced. Malformed inputs impose no condition.

[Radius.lean](StrictStability/Radius.lean) uses the Euclidean operator norm and orders products so the first letter acts first. `tendsto_jsr`, `tendsto_max_root` and `jsr_le_root` relate the joint radius to maximal norms at finite lengths. [Switching.lean](StrictStability/Switching.lean) proves `stable_iff_switching` for all switching laws and initial vectors.

For the witness lemma, [Witness.lean](StrictStability/Witness.lean) proves `critical_witness` and `critical_of_long_products`. At radius one, a product bound $D\ge1$ yields a uniformly recurrent two-sided sequence with every factor norm at least $D^{-2}$. [PatternWitness.lean](StrictStability/PatternWitness.lean) treats repeating patterns of allowed letters. Under the product bound, a positive lower bound along arbitrarily long runs of complete periods suffices for criticality.

### 2. Paperfolding extremal sequences

[FoldWindows.lean](StrictStability/FoldWindows.lean) defines `Fold.Paperfolding` using nested alternating parity classes. [FoldHierarchy.lean](StrictStability/FoldHierarchy.lean) proves uniform recurrence and aperiodicity. The two finite-word lemmas drive the recognition argument:

- **Decimation.** [FoldDecimation.lean](StrictStability/FoldDecimation.lean) and [FoldRealization.lean](StrictStability/FoldRealization.lean) reduce a word of length $2m+1$ to length $m$, square the parameter and conjugate the kernel.
- **Fourth-order loss.** [FoldTraces.lean](StrictStability/FoldTraces.lean) bounds the quartic loss from below by $2s^4$ per bad eight-sign window. [FoldPeriod.lean](StrictStability/FoldPeriod.lean) gives zero loss at this order when all windows are good.

[FoldGermD.lean](StrictStability/FoldGermD.lean) and [FoldGermTrace.lean](StrictStability/FoldGermTrace.lean) compute the local expansions. [FoldAnalyticCut.lean](StrictStability/FoldAnalyticCut.lean) bounds the fifth-order remainder uniformly across a cut. The [finite-interval induction](StrictStability/FoldTail.lean) gives the [expansion at all scales](StrictStability/FoldAllScales.lean) used in [Loss.characterization](StrictStability/FoldExpansion.lean).

[Fold.zeroExponent_pairs](StrictStability/FoldExponent.lean) proves that a shift-invariant probability measure has zero exponent for either pair if and only if its support is contained in the [closed set of paperfoldings](StrictStability/FoldClosed.lean). [Fold.ZeroExponent](StrictStability/FoldSupport.lean) says that zero is the greatest lower bound of the mean log norms of length-$n$ products divided by $n$, over $n\ge1$. Recurrence matters for individual sequences: [Fold.nonrecurrent_extremal](StrictStability/FoldFlip.lean) gives a single nonrecurrent sequence outside the paperfoldings that is extremal for both families at every $k\ge100$.

### 3. An infinite computation with three local relations

[Table.lean](StrictStability/Table.lean) checks the root and the relations from $j$ to $j+1$, $2j$ and $2j+1$. The compactness lemmas `extends_iff` and `produces_iff` underlie [Table.effectively_closed](StrictStability/TableSearch.lean): impossible output prefixes are recursively enumerable for finite, primitively codable alphabets.

Conversely, [Table.Tape.realize](StrictStability/TableAlphabet.lean) realizes exactly the sequences avoiding a recursively enumerable set of forbidden prefixes over a finite, primitively codable alphabet with a chosen blank. [TableBlocks.lean](StrictStability/TableBlocks.lean) supplies the fixed-width coding and [Machine.lean](StrictStability/Machine.lean) the Boolean compiler. The [threshold construction](StrictStability/TableRealization.lean) produces precisely the [all-zero output or a single change from zero to one at a positive level in $S$](StrictStability/TableThreshold.lean).

Both directions are uniform in the input. A `Table.Description` lists the roots, the three binary relations and the output at each label. [Table.prefix_program](StrictStability/TableUniformSearch.lean) gives a primitive recursive map from a description to an index for the program recognizing its nonextendible prefixes. In the other direction, [Table.compile_prefix](StrictStability/TableCompiler.lean) gives a primitive recursive map from a program index to a description. The [universal table](StrictStability/TableUniversal.lean) reads the index from the first true bit on a separate Boolean track.

### 4. Reading a table with paperfolding sequences

[Reader.reader_lemma](StrictStability/RestrictedReader.lean) handles at most $2^d$ allowed phase-label pairs. The graph has eight vertices, $6+2d$ tracks and at most $8\cdot2^{26+5d}$ edges. Each edge emits between one and eight signs per track, at most $26+5d$ signs in total.

[GraphEnumeration.lean](StrictStability/GraphEnumeration.lean) implements the decoder by indexing a list of allowed pairs. `Reader.readBook_graph` proves the reader lemma for this decoder. For decidable table relations, `Reader.enumerateEdges` lists the legal edges with their labels and emitted words. `Reader.enumerateEdges_spec` identifies this enumeration with the graph used in the proof.

[ReaderSound.lean](StrictStability/ReaderSound.lean) and [ReaderBridge.lean](StrictStability/ReaderBridge.lean) recover a table solution and a compatible 2-adic center $\theta$ from an admissible two-sided path. At position $n$ with $n+\theta\ne0$, the reader outputs the label at level $\lfloor v_2(n+\theta)/2\rfloor$ after applying the table's output map. [Placement.lean](StrictStability/Placement.lean) realizes every permitted solution at $\theta=1/3$.

[Tracks.lean](StrictStability/Tracks.lean) translates admissibility into matrix products. The [universal language](StrictStability/UniversalLanguage.lean), [graph](StrictStability/UniversalGraph.lean) and [reader](StrictStability/UniversalReader.lean) use two output bits: one selects the program and the other marks the threshold.

### 5. From the first marked level to one scalar

[Clock.lean](StrictStability/Clock.lean) proves the five-dimensional reset and readout identities. The readout $1-F_m(t-2^{-m})^2$ tests the length $m$. [ClockSpacing.lean](StrictStability/ClockSpacing.lean) and [ClockRealization.lean](StrictStability/ClockRealization.lean) relate the first marked level $n$ to spacing $m=4^n$ in both directions. [Marked.critical_set](StrictStability/Marked.lean) combines the marked cases $t=2^{-4^n}$ with the unmarked case $t=0$.

[MarkedPair.lean](StrictStability/MarkedPair.lean) and [PairCode.lean](StrictStability/PairCode.lean) encode the first returns with two nilpotent generators. [MarkedBounds.lean](StrictStability/MarkedBounds.lean) and [SchurPair.lean](StrictStability/SchurPair.lean) establish the uniform bound and strict Schur property through this encoding.

[Reduction.lean](StrictStability/Reduction.lean) proves `stable_iff_halts`. For completeness, [CompletenessHard.lean](StrictStability/CompletenessHard.lean) pads the reduction to fit any prescribed interval, using dyadic codes $(a,b)$ for $a/2^b$. [CompletenessSearch.lean](StrictStability/CompletenessSearch.lean) gives the converse semidecision procedure by searching finite rational row-sum tests. [Completeness.lean](StrictStability/Completeness.lean) combines these results in `SigmaOneComplete`.
