# What Lean proves about computational complexity

The manuscript numbers follow the 30 December 2026 draft. All declarations below begin with `Equilibrium.`. See [the full Lean statements](verification/Statements.txt) to inspect the hypotheses.

| Question | Strongest checked result |
|---|---|
| Can the two-consumer, two-good test be run in $O(T^2\log T)$ time and $O(T^2)$ space? | Yes, in the specified arithmetic and comparison RAM model. `Fast.theorem2` combines correctness and resource bounds. |
| Does guessing bits and solving a rational LP decide the economic questions? | Yes, for arbitrary finite dimensions under the stated positivity and utility assumptions. |
| How large are these LPs? | `Complexity.bit_bounds` bounds their binary length by an explicit degree-nine polynomial in the encoded input length plus one. |
| Does each reduction preserve yes and no answers? | Yes. The polynomial-size tables output the exact serialized samples. Each date reads at most one literal. |
| Which computational results are taken as given? | Signed 3-SAT hardness and polynomial-time feasibility of rational LPs. The [uniformity guide](UNIFORM.md) explains the three implementation proofs. |

## The graph test

The theorem assumes at least one observation and a linear order on the observation labels. Write $T$ for their number. The machine uses exact arithmetic, comparisons, constant-size records and constant-time indexed memory access. The result is

```math
\begin{aligned}
 \texttt{accept}(M)&=\texttt{true}\quad\Longleftrightarrow\quad M\text{ is rationalizable},\\
 \texttt{time}(M)&\le 12000\,T^2(1+\lfloor\log_2 T\rfloor),\\
 \texttt{words}(M)&\le 4000\,T^2.
\end{aligned}
```

The constants come from the charges in [Runtime.lean](Equilibrium/Runtime.lean). They are conservative. The bounds apply at $T=1$ too.

1. **Generate the bounds.** Each ordered date pair contributes at most four cross-date implications. The start and forbidden bounds add two records per date. Including both endpoints of every implication gives at most $2T+8T^2$ key occurrences. See [Buckets.lean](Equilibrium/Buckets.lean).
2. **Remove redundant local implications.** Sort dates in ascending order, with cuts descending inside each date. Strict bounds precede weak bounds at a tied cut. Link consecutive entries at the same date. The new local edges are sound by the ordering. Every old local implication has a path along the chain by transitivity and completeness of this ordering. `Fast.paths` proves equality of reachability relations, including duplicate keys. See [Sparse.lean](Equilibrium/Sparse.lean).
3. **Address the graph.** Merge sort has a proved comparison and storage bound. A binary search maps each key to a slot. Identical keys reach the same slot. The slot determines the key, so paths lift back to the original graph. Unused slots have no outgoing arcs. There are at most $2T+12T^2$ edges and $2T+2|E|$ searches. See [SortCost.lean](Equilibrium/SortCost.lean), [KeyIndex.lean](Equilibrium/KeyIndex.lean) and [Indexed.lean](Equilibrium/Indexed.lean).
4. **Mark reachable slots.** Initialize the stack with all roots. Pop a slot and expand its outgoing list only on the first visit. Every scanned entry generates one push. The fuel equals the root count plus all adjacency entries. The trace bounds expanded rows, pops, scans and peak stack depth. `Worklist.correct` equates the final marks with reflexive transitive reachability. See [Worklist.lean](Equilibrium/Worklist.lean).
5. **Account for the whole test.** Linear work uses 128 time units and 64 words per scan unit, where the unit count is $1+T+T^2+\#\text{keys}+|E|$. Sorting, searching and marking have separate counters. The proof bounds their sum. `Fast.economic` relates rejection of marked forbidden bounds to the utility criterion.

The RAM convention treats the sorted list as an array, sublists as shared slices, and marks and adjacency headers as indexed cells. The linear scan charges are stipulated in the cost model. Lean proves the bounds on that model. It does not derive costs for compiled Lean list operations, measure elapsed time, or bound the bit cost of exact real arithmetic.

## Certifying rationalizability

The verifier has two stages. First choose one branch per disjunctive row. Then solve the corresponding linear inequalities. In the general model the auxiliary values represent the ordinal ranking of observed bundles. When a bundle at date $r$ is affordable at $t$, its value must be weakly lower. Strict affordability requires a strict value gap. The separable models use quantities and positive multipliers. Comparing the marginal conditions only within a good implements additivity. Comparing them across states implements a state-independent index. Hidden incomes remove the income constraints.

[LinearGuess.lean](Equilibrium/LinearGuess.lean) replaces a finite family of strict inequalities by weak inequalities with a homogeneous scaling variable. Any finite set of positive gaps can be scaled to at least one. Positive rescaling in the reverse direction preserves signs. This avoids any assumed numerical tolerance. The resulting LP has rational coefficients and real unknowns. [Certificates.lean](Equilibrium/Certificates.lean) proves both directions of each economic test.

For $h$ consumers, $t$ dates and $s$ goods set $v=hts+ht$. There are $v+1$ LP variables after homogenization. For $r$ Boolean choices there are $2r+1$ rows including the scale constraint.

| Model | Number $r$ of guessed bits, with harmless padding |
|---|---|
| General preferences | $hts+ts+ht+2ht^2$ |
| Additive, expected utility, or hidden-income test | $hts+ts+2ht+ht^2s^2$ |

[FieldProgram.lean](Equilibrium/FieldProgram.lean) constructs arithmetic instructions from indices alone. One selected instruction subtracts two operands. Each operand is zero, one, a data field or a price divided by a weight. `general_matrix` and `separable_matrix` prove that evaluation produces the required LP exactly. `work_bound` charges at most $9(2r+1)(v+2)$ reads, arithmetic operations and writes for evaluating the indexed instructions. This count excludes producing the indexing scheme and converting rationals to binary. The separate binary program in [UniformCompiler.lean](Equilibrium/UniformCompiler.lean) handles both tasks in polynomial time.

[CertificateSize.lean](Equilibrium/CertificateSize.lean) proves an upper bound of $533N^9$ bits for a fixed-width packet when $N\ge1$ dominates the dimensions and input widths. A separate proof in [InputBits.lean](Equilibrium/InputBits.lean) treats the actual self-delimited representation. For $n$ equal to the sample bit length plus one, it proves $r\le5n^5$ and an LP word bound

```math
R+1+(L+1)+R(F+LF),\qquad R=10n^5+1,\quad L=2n^3+1,\quad F=4(4n+1)+7.
```

The LP is generated after the guess. Only the choice bits need to be supplied by the certificate.


## Uniform reductions and assumptions

### A single input literal per date

The source instance has $v+1$ variables and $c+1$ clauses. Each of three positions per clause can contain any variable and either sign. Repeated variables and complementary literals are allowed. The binary encoding uses unary dimension headers, a sign bit and a unary variable index for each occurrence. Sample dimensions are unary. Rational data fields use a sign bit, a binary numerator magnitude and a binary denominator with self-delimiting lengths. The common weights for the EU classifications are fixed and uniform.

[Design.lean](Equilibrium/Design.lean) gives each output date an optional input address and a table with $2(v+1)$ possible entries. To fill the entry for literal $\ell$, evaluate the reduction on the formula that has $\ell$ in every position and take just this date's row. Locality proves that replacing all the other literals this way leaves the desired row unchanged. A missing address signifies a constant row. The theorem `Design.read` identifies the concatenated output with the sample encoding.

[Encoding.lean](Equilibrium/Encoding.lean) bounds the bit length of the entire table, including addresses, delimiters and the header. [Projections.lean](Equilibrium/Projections.lean) and [Strong.lean](Equilibrium/Strong.lean) instantiate that bound by explicit polynomials of the dimensions. The quantifiers matter. For every choice of dimensions there exists **one table that works for every formula of those dimensions**, in both directions. This is a nonuniform statement. The new reductions construct the tables in polynomial time with explicit choices of enumeration. The size and uniformity columns below refer to their respective constructions. Both give the same market classifications.

All names in the table below are relative to `Equilibrium.Complexity`. Set $k=n=0$ for the smallest market in each row. Here $k$ counts extra consumers and $n$ extra goods or states.

| Draft | Restricted market | Earlier table size proof | Uniform classification |
|---|---|---|---|
| Theorem 3 | 2 consumers, $4+n$ goods, unit incomes and positive supplies | `Four.projection3` | `UniformD.restricted3` |
| Theorem 4 | $3+k$ consumers, $2+n$ goods, relative prices 1 and 2, polynomially bounded positive integers | `Strong.projection4Low` | `Uniform.strong4` |
| Theorem 5 | $3+k$ consumers, two goods, relative prices 2 and 10, polynomially bounded positive integers | `TwoGoods.projection5` | `Uniform.strong5` |
| Theorem 6 | Two consumers, $3+n$ goods, unit incomes and positive supplies | `Multi.projection6` at $k=0$ | `UniformK.restricted6` |
| Corollary 2 | Additional consumers in the separable models | `Multi.projection6` and `TwoGoods.projection5` | `UniformK.theorem6` and `Uniform.theorem5` |
| Theorem 9 | $2+k$ consumers, $3+n$ states, hidden incomes, positive supplies and strict inverse ordering | `Hidden.projection9` | `UniformN.restricted9` |

The Boolean parameters `eu` and `strict` select state-independent EU versus ordinary additivity and strict versus weak concavity, respectively. Fixed dimensions use finite types, for example `Bool ⊕ Fin k` for $2+k$ consumers. The full conclusions appear in [Implementation.lean](Equilibrium/Implementation.lean). `Uniform.strong4` and `Uniform.strong5` use the conventional strong form in which the problem stays hard when every integer is bounded by an explicit polynomial in the observation count. The cap for Theorem 4 is $`(n+1)\,\texttt{cap}(T,T,k)`$, with `cap` defined in [ThreeVerifier.lean](Equilibrium/ThreeVerifier.lean). Theorem 5 takes $n=0$.

### The computation model and two external assumptions

[Complexity.lean](Equilibrium/Complexity.lean) defines finite-control machines on a fixed finite number of binary stacks. A step reads stack tops and performs at most one push or pop per stack. `Poly` permits a polynomially clocked machine and finite sequential composition. [ProgramCost.lean](Equilibrium/ProgramCost.lean) shows that the resulting sequence has polynomial total first-halting time and output length. `InNP` uses a polynomial-length binary witness and a polynomial verifier. `Hard` quantifies over all binary languages in this NP class. A many-one map must output valid encoded target inputs. The typed problems make claims on valid inputs, without specifying the treatment of malformed economic data.

The two external results appear as explicit theorem arguments. The last three rows identify the proofs of the implementation obligations.

| Argument | Statement | Status or use |
|---|---|---|
| `Hard sat` | Signed 3-SAT in this representation is NP-hard for the defined machines. | Assumed for hardness |
| `PolynomialLP` | A polynomial-time program decides feasibility of arbitrary dense rational LPs with real unknowns. | Assumed for membership |
| `TableReader` | A polynomial-time program reads any encoded literal lookup table and applies it to a formula. | Proved by `Reader.tableReader` |
| `Prepare D a` | A single polynomial-time program copies the input and writes the specified table of its dimensions. | Proved for all five explicit families in `implementations` |
| `Compiler H S a` | A polynomial-time program reads the sample and guess, indexes and writes the prescribed matrix, up to permutations of rows and columns. | Proved by `compiler` for all models |

[Membership.lean](Equilibrium/Membership.lean) proves that a matrix writer and LP solver suffice, including guess packing, padding and feasibility under reindexing. `Complexity.karp` composes table construction with evaluation. `Complexity.classify` combines membership with transitivity of many-one reductions. [Strong.lean](Equilibrium/Strong.lean) restricts inputs while preserving the verifier and the reduction.

The [uniformity guide](UNIFORM.md) gives the names of the unconditional polynomial-time maps. A separate [counterexample](Equilibrium/Nonuniform.lean) shows why the old size bounds alone could never imply a uniform generator for every possible design.

## Appendix Q.1

[EqFull.lean](Equilibrium/EqFull.lean) supplies a separate unconditional reduction theorem, `ThreePartition.proposition6_full`. Given positive weights satisfying the 3-PARTITION bounds and sum, the constructed market has a utility rationalization exactly when the consumers admit a disjoint covering by triples of the required weight. In the formalization the number of groups is $m+2$, so every number of groups at least two is included. The proof covers rounding, strictly ordered relative prices, the constant price sum, constant incomes, and the bound $M^2S$ on positive integral data. This result is independent of the two external assumptions. The additional uniform complexity classification for this source problem remains open.

