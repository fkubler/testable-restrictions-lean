# Testable restrictions on the equilibrium correspondence in Lean 4

Lean 4 formalization of Felix Kübler, *Tractability of testable restrictions on the equilibrium correspondence*, draft of December 30, 2026. The numbering is that of this draft.

The project builds with Lean 4.19.0 and mathlib v4.19.0. It uses no `sorry` and no added axioms. The NP-completeness theorems take two standard results as hypotheses, and some parts of the paper are not formalized. See [What is assumed](#what-is-assumed) and [What is not covered](#what-is-not-covered).

## Where to start

- [RESULTS.md](RESULTS.md) links the results of the paper to their Lean declarations and states the scope of each.
- [Implementation.lean](Equilibrium/Implementation.lean) contains the final complexity theorems. `classifications` covers Theorems 3, 4, 5, 6 and 9, and `restrictions` covers their restricted versions.
- [Market.lean](Equilibrium/Market.lean) proves Theorem 2. This is a good first proof to read.
- [COMPLEXITY.md](COMPLEXITY.md) explains the graph algorithm, the certificates and the model of computation. [UNIFORM.md](UNIFORM.md) explains why the reductions run in polynomial time.
- [Statements.lean](Statements.lean) prints 180 selected statements. The output is in [Statements.txt](verification/Statements.txt) and can be read without installing Lean.

## Main results

All names are below `Equilibrium`.

| Paper | Lean | Content |
| --- | --- | --- |
| Theorem 1, Corollary 1 | `TwoDates.Data.theorem1`, `corollary1`, `theorem1_utility` | Two consumers, two goods, two observations |
| Theorem 2 | `Market.theorem2`, `Fast.theorem2` | The implication graph is an exact test. The second version adds the time and space bounds. |
| Proposition 1 | `Projection.proposition1_of_rank` | Price matrices of rank at most two |
| Theorems 3 and 4 | `Complexity.UniformD.restricted3`, `Complexity.Uniform.strong4` | NP-completeness with general utility |
| Lemma 1, Propositions 2 and 3 | `CommonBeliefs.lemma1_eu`, `lemma1_additive`, `Separable.proposition2`, `proposition3_utility` | Tests for separable utility |
| Theorems 5 and 6 | `Complexity.Uniform.strong5`, `Complexity.UniformK.restricted6` | NP-completeness with additive or expected utility |
| Corollary 2 | `Complexity.corollary2_positive`, `Complexity.Uniform.strong5` | All fixed dimensions except two by two, with positive incomes |
| Theorems 7 and 8, Proposition 4 | `CommonBeliefs.theorem7_eu`, `theorem8_suff_eu`, `theorem8_sharp_eu`, `proposition4_eu` | Unobserved incomes and common beliefs |
| Theorem 9 | `Complexity.UniformN.restricted9` | NP-completeness with unobserved incomes |
| Lemma 2 | `Pairs.garp_iff_pairwise`, `Pairs.sarp_iff_pairwise` | Pairs suffice with two goods |
| Propositions 5, 6 and 7 | `Partition.claimQ1_utility`, `ThreePartition.proposition6_full`, `Signs.Data.proposition7` | Partly covered, see below |

## What is assumed

Every NP-completeness theorem has two explicit hypotheses. Both are well-known theorems that are not proved here.

| Hypothesis | Meaning |
| --- | --- |
| `Hard sat` | 3-SAT is NP-hard. `Complete sat` in `classifications` also says that it is in NP. |
| `PolynomialLP` | Feasibility of rational linear programs can be decided in polynomial time. |

Both refer to the encodings and the machine model defined in [Complexity.lean](Equilibrium/Complexity.lean). The reductions themselves, their running times and all economic equivalences are proved without these hypotheses. The other results in the table do not use them.

The time bound in Theorem 2 counts arithmetic operations, comparisons and memory accesses in a model specified in [Runtime.lean](Equilibrium/Runtime.lean). The costs of the basic steps are part of this model.

## What is not covered

For these parts one has to rely on the proofs in the paper.

| Paper | Missing in Lean |
| --- | --- |
| Theorems 6 and 9 | The last sentence of each theorem, on differentiable utility and positive individual quantities |
| Theorem 7 | The count of $O(T)$ comparisons |
| Proposition 1 | The algorithm in Appendix F.1 |
| Proposition 5 | Weak NP-completeness. Lean proves that the market is rationalizable if and only if the PARTITION problem has a solution. |
| Proposition 6 | Strong NP-completeness. Lean proves the equivalence with 3-PARTITION and the bounds on the integers in the data. |
| Proposition 7 | That the finite list can be computed. Lean proves that it exists. |
| Section 3.6 | The graphs for SARP and SSARP |
| Sections 3.5 and 6.4 | The numerical examples |
| Section 6.6 | The rejection test |
| Section 6.8 | Smooth preferences and interior choices |
| Section 6.11, Appendix O | NP-completeness with unknown beliefs. Some steps are proved, see [RESULTS.md](RESULTS.md). |

Some proofs differ from the paper. The main cases are Theorems 4 and 9, see [RESULTS.md](RESULTS.md).

Lean checks the formal statements. Whether they say the same as the paper is a mathematical judgment, which depends on these definitions.

| Notion | Definition |
| --- | --- |
| Rationalizability by general utility | `Budgets.Rational` in [Afriat.lean](Equilibrium/Afriat.lean), `General` in [Certificates.lean](Equilibrium/Certificates.lean) |
| Rationalizability by additive or expected utility | `Separable` in [Certificates.lean](Equilibrium/Certificates.lean), `Optimal` and `Bernoulli` in [Supporting.lean](Equilibrium/Supporting.lean) |
| Unobserved incomes | `Rational` in [Supporting.lean](Equilibrium/Supporting.lean), the order (9) is `Ordered` in [CommonBeliefs.lean](Equilibrium/CommonBeliefs.lean) |
| Data and decision problems | `Sample` and `market` in [Membership.lean](Equilibrium/Membership.lean), `restricted` in [Strong.lean](Equilibrium/Strong.lean) |
| NP, reductions, NP-completeness | `InNP`, `Reduces`, `Hard` and `Complete` in [Complexity.lean](Equilibrium/Complexity.lean) |

## Rebuilding

Install [elan](https://github.com/leanprover/elan) and Git. The first run needs network access and about 5 GB of disk space for mathlib.

```sh
git clone https://github.com/fkubler/testable-restrictions-lean.git
cd testable-restrictions-lean
lake exe cache get
bash verify.sh
```

On recent macOS versions `lake exe cache get` can stop with a `dyld` error about `__DATA_CONST`. In that case run the same tool through the interpreter afterwards, before the build. Lake otherwise compiles mathlib from source.

```sh
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get
```

`verify.sh` builds the library, runs the four files below and compares their output with the folder [verification](verification).

- [Audit.lean](Audit.lean) collects the axioms used by all 5,369 theorems in the 164 project modules, including private and generated ones. It fails if there is any axiom other than `propext`, `Quot.sound` and `Classical.choice`, which are standard in Lean.
- [CheckUniform.lean](CheckUniform.lean) prints the final complexity theorems and their axioms.
- [Statements.lean](Statements.lean) prints the selected statements.
- [Corollary2.lean](Corollary2.lean) proves Corollary 2 with positive incomes and prints its axioms.

[run.txt](verification/run.txt) records the two verification runs. `shasum -a 256 -c verification/SHA256SUMS` checks the files before a build.
