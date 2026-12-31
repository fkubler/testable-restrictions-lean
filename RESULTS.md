# Result map

The numbering follows the manuscript dated 30 December 2026. All names in this guide have the prefix `Equilibrium.` unless already fully qualified. The [Lean transcript](verification/Statements.txt) gives the full quantifiers and hypotheses. Each result below refers to a proof in the source files.

**How to read the complexity results.** [COMPLEXITY.md](COMPLEXITY.md) covers the graph algorithm, the LP certificates and their sizes. [UNIFORM.md](UNIFORM.md) explains the binary implementations. The five uniform NP-completeness conclusions in [Implementation.lean](Equilibrium/Implementation.lean) require only signed 3-SAT hardness and polynomial-time LP feasibility. The machine proofs use explicit reduction families. Earlier theorems with additional premises remain available as intermediate results.

## 1. Two consumers and two goods

### Theorem 1 and Corollary 1 · §§3.1–3.2 and Appendix B

[TwoDates.lean](Equilibrium/TwoDates.lean) starts from two complete consumption plans subject to both budget equalities, nonnegativity and clearing in each good. Prices are normalized to `(q,1)` and `(r,1)` with `0 < q < r`. The two aggregate bundles are `(X,V)` and `(W,Y)`. Consumer A has incomes `m,n` and B has `i,j`.

| Declaration in `TwoDates.Data` | Checked conclusion |
|---|---|
| `theorem1` | For positive data, strict WARE is equivalent to the four tests. GARP is equivalent to those tests or the additional intersection case. |
| `corollary1` | Strict WARE fails exactly under individual or joint blocking. |
| `strict_nonnegative`, `garp_nonnegative` | Separate boundary tests allowing zero incomes and supplies. |
| `graph_iff`, `theorem1_utility`, `nonnegative_utility` | Connect the two-date GARP formulation to graph acceptance and existence of utility maximizers. |

Strict WARE is a cross-budget condition in this file. The utility conclusion uses GARP. [Applications.lean](Equilibrium/Applications.lean) gives a numerical example where the distinction is decisive.

### Theorem 2 · §§3.3–3.4 and Appendices C and P

For any nonempty finite type of dates and a `Market` with positive relative prices and value balance, [Market.lean](Equilibrium/Market.lean) proves

```lean
M.lines.graph.accepts ↔ M.equilibrium
```

The right side quantifies over both agents’ choices and two fixed utility functions. Each utility is continuous, strictly increasing and concave on the nonnegative orthant. The chosen bundle maximizes it over all affordable bundles at each date. The result permits zero quantities and ties. No generic-position assumption enters the proof.

| Proof step | Declaration and source |
|---|---|
| Parametrize allocations by A’s first-good purchase at each date | [`Market.parametrize`](Equilibrium/Market.lean) |
| Reduce GARP cycles to pairs in two dimensions, including tied prices and choices | [`Pairs.garp_iff_pairwise`](Equilibrium/Pairs.lean), also `Pairs.sarp_iff_pairwise` for Lemma 2 |
| Translate both agents’ comparisons into threshold implications | [`tests_iff_garp`, `Lines.arcs_iff`, `Lines.graph_iff`](Equilibrium/Lines.lean) |
| Show that reachability preserves every feasible assignment | [`System.sound`](Equilibrium/Graph.lean) |
| Recover one scalar per date realizing exactly the marked bounds, including equal cuts | [`System.midpoint`, `System.correct`](Equilibrium/Graph.lean) |
| Obtain positive Afriat multipliers and construct utility from finitely many affine supports | [`garp_iff_afriat`, `rational_iff_garp`](Equilibrium/Afriat.lean) |
| Combine the pieces | [`Market.graph_iff_garp`, `Market.theorem2`](Equilibrium/Market.lean) |
| Replace reachability by bounded iteration | [`System.flood_iff`, `Market.finite_test`](Equilibrium/FiniteTest.lean) |

The two-good graph uses a weak lower bound for each required vertex and a strict upper violation for each forbidden vertex. A bound carries a date, a real cut, and a Boolean strictness flag. The local relationship `Bound.forces` includes every consequence along the sorted chain at a date. If no forbidden vertex is marked, the midpoint between the largest marked cut and the smallest unmarked cut realizes the required comparisons.

**Size and time.** [Runtime.lean](Equilibrium/Runtime.lean) proves `Fast.theorem2` for the indexed Boolean graph test. The proof replaces all same-date implications by a sorted chain, preserves every path and handles duplicate keys. There are at most 2T + 8T² key occurrences and 2T + 12T² coded edges. The bound is 12,000T²(1 + ⌊log₂ T⌋) time units and 4,000T² words under the [RAM conventions](COMPLEXITY.md). The SARP pair lemma leaves the shifted graph for identical budgets in §3.6 open, as well as the strict Afriat refinement.

### Proposition 1 · §5 and Appendix F

[`Projection.Data.proposition1`](Equilibrium/Projection.lean) gives attained interval endpoints, lifts every point in the projected interval to a feasible bundle, and preserves both cross-expenditure matrices. [`Projection.Data.proposition1_utility`](Equilibrium/Utility.lean) gives the economic equivalence for positive prices and nonempty finite goods and dates.

[RankTwo.lean](Equilibrium/RankTwo.lean) derives `p(t) = base + q(t) · v` after dividing each budget by the positive numeraire price. `Projection.rank_iff_normalized_line` uses row rank defined by the largest linearly independent family of rows. `Projection.proposition1_of_rank` proves the graph criterion from the raw rank bound, including the constant case. The one-sort implementation of Appendix F.1 remains open.

## 2. Additive and expected utility

Here EU means state-independent expected utility. A Bernoulli index is continuous, strictly increasing and strictly concave on the nonnegative half-line. It may have kinks. The weak version relaxes strict concavity and keeps strict monotonicity.

| Paper | Proof and scope |
|---|---|
| Lemma 1, §6.1 and Appendix G | [`CommonBeliefs.lemma1_eu`, `lemma1_additive`, `lemma1_eu_weak`, `lemma1_additive_weak`](Equilibrium/Supporting.lean) prove necessity and sufficiency of the marginal test per consumer. They cover zero expenditure and repeated quantities. EU permits comparisons across states. Additivity compares the same coordinate across dates. |
| Multiplicative graph test | [`WeightGraph.potential_iff`, `ratio_test`, `graph_eu`, `graph_additive`](Equilibrium/WeightGraph.lean) and the weak versions connect cycle products to multipliers and optimality for specified choices. |
| Proposition 2, §6.2 and Appendix H | [`Separable.proposition2`](Equilibrium/Separable.lean) handles two ordered ratios, within-date ordering, and the response disjunction. The three models are ordinary weak additivity, strict additivity and strict EU. `additive_equal`, `eu_equal`, and `weak_equal` handle coincident ratios at the support level. |
| Proposition 3, §6.3 and Appendix I | [`Separable.proposition3_utility`](Equilibrium/Separable.lean) eliminates the two unobserved shares through four affine endpoint tests. Its hypotheses include normalized and correctly ordered adjusted ratios, date consistency and the requisite nonempty interval. |

In these modules, `Optimal` compares utility against every affordable nonnegative alternative. For ordinary additivity one can set every weight to one. For EU, the index is common across states for each consumer. Common beliefs across consumers do not require common utility indices.

## 3. Observed incomes and the reductions

The following files use two equivalent styles of signed three-literal clauses. `ThreeAgents.Formula` indexes the three positions by `Fin 3`. `Reductions.Selection.ThreeSAT` uses the constructors of `Reductions.Pos`. Each occurrence records a variable and the truth value satisfying that literal. [`Reductions.Reduction.monotone_iff`](Equilibrium/Reductions.lean) proves the conversion to monotone not-all-equal instances, with distinct occurrence positions even when a variable repeats.

### Theorem 3 · two consumers, L ≥ 4

The endpoint is [`Reductions.D.Replication.signed_to_many_goods`](Equilibrium/ManyGoods.lean). It proves that the constructed dates are finite, the dimension is L, prices and supplies are positive and rational, and a clearing allocation with unit incomes and utility maximization exists exactly for satisfiable instances.

[Ranking.lean](Equilibrium/Ranking.lean) constructs the lists, [FourGoods.lean](Equilibrium/FourGoods.lean) encodes their comparisons in prices, and [Restriction.lean](Equilibrium/Restriction.lean) removes isolated vertices. [FourGoodsSAT.lean](Equilibrium/FourGoodsSAT.lean) composes the four-good GARP equivalence. [Replication.lean](Equilibrium/Replication.lean) splits good four into equally priced copies and proves that pooling arbitrary allocations recovers every cross-expenditure. [Utility.lean](Equilibrium/Utility.lean) supplies the link from walks to utility maximization.

### Theorems 4 and 5 · H ≥ 3, two goods

[`ThreeAgents.Expanded.integer_regular`](Equilibrium/Prices.lean) handles continuous, strictly increasing, concave utilities. [`integer_common`](Equilibrium/ExtraAgents.lean) proves the same equivalence for one strictly concave Bernoulli index shared by all agents. The objective `u(x₁) + u(x₂)` omits the harmless common factor 1/2. [`integer_data`](Equilibrium/ExtraAgents.lean) verifies positive integer data with explicit bounds.

The proofs share the construction from Appendix J. [ThreeAgents.lean](Equilibrium/ThreeAgents.lean) extracts a satisfying assignment even under a weaker monotonicity requirement. [Labels.lean](Equilibrium/Labels.lean) and [ThreeAgentEU.lean](Equilibrium/ThreeAgentEU.lean) construct the common utility and optimal choices. An arbitrary finite type of additional people gives populations beyond three.

**Price restriction.** Theorem 5 uses relative prices 2 and 10. For Theorem 4, [PairPrices.lean](Equilibrium/PairPrices.lean) reuses the labels at relative prices 1 and 2 with inactive income 3. [PairWitness.lean](Equilibrium/PairWitness.lean) proves sufficiency and [PairExtract.lean](Equilibrium/PairExtract.lean) necessity. This is a different construction from Appendix E. [ThreeReplicate.lean](Equilibrium/ThreeReplicate.lean) duplicates the second good and [PairSizes.lean](Equilibrium/PairSizes.lean) proves polynomial bounds on the positive integers. The exact two-good price restriction and the extension to more goods are both included. See `Complexity.Strong.signed_low` and the classifications `Complexity.Uniform.strong4` and `Complexity.Uniform.strong5`.

### Theorem 6 and Corollary 2 · H ≥ 2, L ≥ 3

[`Reductions.K.More.signed_to_expected_utility` and `signed_to_additive`](Equilibrium/ThreeGoods.lean) prove both directions of the economic reductions. The additional types `H` and `L` count people beyond two and goods beyond three. Set either to `Empty` to obtain the corresponding base dimension. The parameter `strict` can be instantiated with `True` or `False`.

The EU result uses fixed uniform probabilities. `valid_data` proves positivity and rationality of observed data, and `principal_wealth` gives unit incomes in the two-person case. The construction supports positive witness quantities, using a fixed premium and allowing kinks. [SeparableSize.lean](Equilibrium/SeparableSize.lean) and [SeparableLocal.lean](Equilibrium/SeparableLocal.lean) give the rational maps, widths and locality. The uniform classifications cover the dimensions of Corollary 2. [Corollary2.lean](Corollary2.lean) adds the restriction to strictly positive incomes for all these dimensions. The differentiability refinement remains open.

## 4. Hidden incomes and common beliefs

[CommonBeliefs.lean](Equilibrium/CommonBeliefs.lean) treats the finite multiplier criterion. [Supporting.lean](Equilibrium/Supporting.lean) lifts it to utility maximization. Each consumer has a single Bernoulli index across all states and dates. The index may vary across people. Income equals the cost of the assigned bundle. Theorems permitting zero individual quantities use the nonnegative consumption domain.

Write ρ for prices divided by positive common state weights. `CommonBeliefs.Ordered` says that whenever supply in state i exceeds supply in state j at a date, ρ at i is strictly smaller than ρ at j. In particular, equal adjusted prices force equal supplies. The converse about ties is unnecessary when kinks are allowed.

| Paper | Declaration in `CommonBeliefs` and precise scope |
|---|---|
| Necessity of (9) | `order_necessary` follows from individual support and clearing. `rational_iff` connects support to utility maximization. |
| Theorem 7 | `theorem7_eu` proves that (9) is necessary and sufficient for an arbitrary finite sample with two states and at least two people. States use the type `Bool`. |
| Theorem 8, sufficiency | `theorem8_suff_eu` gives the same equivalence for any finite state space when there are at least as many people as dates. |
| Theorem 8, sharpness | `theorem8_sharp_eu` constructs positive supplies at identical prices for any prescribed positive beliefs, three distinct states, and 1 ≤ H < T. The sample satisfies (9) and has no H-person rationalization. [`Applications.subsamples`](Equilibrium/Applications.lean) proves that all its subsamples of size at most H pass. |
| Proposition 4 | `proposition4_eu` gives one positive dataset passing (9) under uniform beliefs and failing rationalization under every fixed positive vector when there are three distinct states and 1 ≤ H < T. |

Positive weights need not be normalized when scaling the entire objective has no effect. Statements about estimating a probability vector impose the unit sum explicitly. The smooth interior refinement in §6.8 is outside the proof.

### Theorem 9 · H ≥ 2 and S ≥ 3

The main statement is [`Reductions.N.Large.signed_to_all_dimensions`](Equilibrium/HiddenIncome.lean). Give it any finite signed three-literal formula, a number k of extra people and a number n of extra states. The constructed market has 2 + k people and 3 + n states. Uniform probabilities are fixed. Lean proves an equivalence with actual EU utility maximization. `dimensions`, `positive`, and `strict_order` check the dimensions, positivity, and strict inverse ordering of the constructed adjusted prices and supplies. The actual price vectors are divided by the number of states, making their adjusted prices equal to the constructed ones.

The following proof steps explain where the formalization departs from Appendix N.

1. [Reductions.lean](Equilibrium/Reductions.lean) proves the graph equivalence and the two-person, three-state reduction. `Reductions.Reduction.signed_to_eu`, `linear_size`, and `data_bound` give the base case and explicit bounds for its number of dates, exponents, numerators and denominators.
2. [MoreStates.lean](Equilibrium/MoreStates.lean) adds states above the original price range. Each extra state can keep its own price across all main dates. The two principal consumers share its supply equally.
3. [Exclusion.lean](Equilibrium/Exclusion.lean) proves that the k auxiliary dates select k distinct people. Each of these people receives at most a small quantity ε in the own state at every main date.
4. [Occupancy.lean](Equilibrium/Occupancy.lean) keeps the original two-person supplies even as the population grows. The k selected people together buy less than 1/P from the own supply 13/P. At least one of the two remaining people buys more than 6/P, exceeding the entire target supply 4/P. The multiplier comparison along an arrow then rules out a monochromatic cycle.
5. [Gluing.lean](Equilibrium/Gluing.lean) combines the two principal consumers with the auxiliary consumers by extending their allocations by zero on inactive dates. [HiddenIncome.lean](Equilibrium/HiddenIncome.lean) completes both directions and returns to utility maximization with uniform beliefs.

The larger construction permits corner allocations and repeated quantities. [HiddenSize.lean](Equilibrium/HiddenSize.lean) and [HiddenVerifier.lean](Equilibrium/HiddenVerifier.lean) prove the rational bit-size bounds in every fixed dimension. `Complexity.UniformN.restricted9` treats positive supplies and strict inverse ordering. The smooth interior realization remains open.

### Fixed unknown and freely varying beliefs · §6.11 and Appendix O

- [BeliefsLP.lean](Equilibrium/BeliefsLP.lean) proves `orderLP_iff` using one positive slack. `unknown_two` and `unknown_many` make this a full rationalizability test in the regimes of Theorems 7 and 8. `unknown_counterexample` proves that passing the linear restrictions can fail to suffice outside those regimes with three or more states. `flexible` gives optimal equal sharing under freely varying date-specific beliefs.
- [Elimination.lean](Equilibrium/Elimination.lean) proves `Elimination.claimO3` and `eliminate_multipliers` for specified individual quantities, `short_walks` for the cycle-length cutoff, a strict Fourier–Motzkin elimination step, and the final rational comparison.
- [CycleTable.lean](Equilibrium/CycleTable.lean) proves the translation to equation (20), bounds on exponent vectors and product dominance. [Reductions.lean](Equilibrium/Reductions.lean) includes `Reductions.N.unknown_drop` and `unknown_exclusion`.

The complete stable-unknown-beliefs hardness reduction of Appendix O.1, the full dynamic program, and the polynomial bit-complexity argument remain open here.

## 5. Further appendix results

| Paper | What is proved | Remaining scope |
|---|---|---|
| Proposition 5, Appendix Q | [`Partition.claimQ1_utility`](Equilibrium/Partition.lean) relates PARTITION with positive integer weights to the two-good, two-date utility problem after scaling by eight. `states_iff` verifies the rectangle-sum recurrence with endpoint flags. `state_bound` gives at most 16(M+1)⁴ states when encoded endpoints lie on the stated grid. | Full preprocessing into rectangles, the general grid guarantee, pseudo-polynomial running time, and weak NP-completeness. |
| Proposition 6, Appendix Q.1 | [`ThreePartition.proposition6_full`](Equilibrium/EqFull.lean) proves the utility equivalence for all 3-PARTITION inputs satisfying the sum and weight bounds. [EqTarget.lean](Equilibrium/EqTarget.lean) constructs the paired dates and [EqGroups.lean](Equilibrium/EqGroups.lean) gives disjoint covering triples. [EqConstant.lean](Equilibrium/EqConstant.lean) restores prices and constant incomes. [EqBound.lean](Equilibrium/EqBound.lean) handles the rounding. All positive integer data are bounded by M²S. | The uniform source-hardness theorem and machine implementation of this additional reduction. |
| Proposition 7, Appendix R | [`Signs.Data.proposition7`](Equilibrium/Signs.lean) proves that finite local representatives preserving expenditure signs suffice for GARP. `Signs.slack_iff` handles a common positive slack for a prescribed finite sign pattern. | Representatives are chosen by classical choice. An effective enumeration of vertices remains open. The [general verifier](Equilibrium/Certificates.lean) takes a separate route via ordinal values. |

## 6. What the audit guarantees

The axiom audit follows transitive proof dependencies for theorems imported from the project modules. It checks for unapproved axioms, including the axiom Lean uses for an unfinished proof. The project includes no assumed economic theorems. In particular the Afriat theorem and the marginal-utility test have local proofs. The audit cannot judge whether a formal definition captures a verbal assumption or whether a weaker theorem covers the intended claim. Use [Statements.lean](Statements.lean) together with the linked definitions to assess those questions.
