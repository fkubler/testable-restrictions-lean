import Equilibrium

/-! Inspect this file in the Lean editor or run lake env lean Statements.lean.
Each line below is checked against the actual declaration in this build. -/

-- Two consumers and two goods
#check Equilibrium.TwoDates.Data.theorem1
#check Equilibrium.TwoDates.Data.corollary1
#check Equilibrium.TwoDates.Data.theorem1_utility
#check Equilibrium.TwoDates.Data.nonnegative_utility
#check Equilibrium.Pairs.garp_iff_pairwise
#check Equilibrium.Pairs.sarp_iff_pairwise
#check Equilibrium.garp_iff_afriat
#check Equilibrium.rational_iff_garp
#check Equilibrium.System.midpoint
#check Equilibrium.System.correct
#check Equilibrium.Market.graph_iff_garp
#check Equilibrium.Market.theorem2
#check Equilibrium.Market.finite_test
#check Equilibrium.Lines.arc_count
#check Equilibrium.Lines.vertex_count
#check Equilibrium.Projection.Data.proposition1_utility

-- Observed incomes
#check Equilibrium.Reductions.D.signed_to_four_goods
#check Equilibrium.Reductions.D.Replication.signed_to_many_goods
#check Equilibrium.ThreeAgents.Expanded.integer_regular
#check Equilibrium.ThreeAgents.Expanded.integer_data
#check Equilibrium.ThreeAgents.Expanded.two_price_vectors
#check Equilibrium.CommonBeliefs.lemma1_eu
#check Equilibrium.CommonBeliefs.lemma1_additive
#check Equilibrium.CommonBeliefs.lemma1_eu_weak
#check Equilibrium.CommonBeliefs.lemma1_additive_weak
#check Equilibrium.Separable.proposition2
#check Equilibrium.Separable.proposition3_utility
#check Equilibrium.ThreeAgents.Expanded.integer_common
#check Equilibrium.Reductions.K.More.signed_to_expected_utility
#check Equilibrium.Reductions.K.More.signed_to_additive
#check Equilibrium.Reductions.K.More.valid_data
#check Equilibrium.Reductions.K.More.principal_wealth

-- Hidden incomes and common beliefs
#check Equilibrium.CommonBeliefs.theorem7_eu
#check Equilibrium.CommonBeliefs.theorem8_suff_eu
#check Equilibrium.CommonBeliefs.theorem8_sharp_eu
#check Equilibrium.Reductions.Reduction.signed_to_eu
#check Equilibrium.Reductions.Reduction.linear_size
#check Equilibrium.Reductions.Reduction.data_bound
#check Equilibrium.Reductions.N.Large.signed_to_all_dimensions
#check Equilibrium.Reductions.N.Large.dimensions
#check Equilibrium.Reductions.N.Large.positive
#check Equilibrium.Reductions.N.Large.strict_order
#check Equilibrium.CommonBeliefs.proposition4_eu
#check Equilibrium.CommonBeliefs.unknown_two
#check Equilibrium.CommonBeliefs.unknown_many
#check Equilibrium.CommonBeliefs.unknown_counterexample
#check Equilibrium.CommonBeliefs.flexible

-- Additional appendix results
#check Equilibrium.WeightGraph.graph_eu
#check Equilibrium.WeightGraph.graph_additive
#check Equilibrium.Elimination.claimO3
#check Equilibrium.Elimination.eliminate_multipliers
#check Equilibrium.Elimination.short_walks
#check Equilibrium.Elimination.equation20
#check Equilibrium.Elimination.fourier_motzkin
#check Equilibrium.Elimination.final_comparison
#check Equilibrium.Partition.claimQ1_utility
#check Equilibrium.Partition.states_iff
#check Equilibrium.Partition.state_bound
#check Equilibrium.ThreePartition.proposition6
#check Equilibrium.ThreePartition.triple
#check Equilibrium.Signs.Data.proposition7
#check Equilibrium.Signs.slack_iff

-- Worked examples and the implication for subsamples
#check Equilibrium.Applications.paper_passes
#check Equilibrium.Applications.tie_result
#check Equilibrium.Applications.blocked_rejected
#check Equilibrium.Applications.subsamples

-- Rank and the sparse indexed graph, arithmetic RAM cost model
#check Equilibrium.Projection.rank_iff_normalized_line
#check Equilibrium.Projection.proposition1_of_rank
#check Equilibrium.Fast.cross_size
#check Equilibrium.Fast.keys_size
#check Equilibrium.Fast.paths
#check Equilibrium.SortCost.time_bound
#check Equilibrium.SortCost.space_bound
#check Equilibrium.KeyIndex.correct
#check Equilibrium.KeyIndex.time_bound
#check Equilibrium.Worklist.correct
#check Equilibrium.Worklist.time_bound
#check Equilibrium.Worklist.space_bound
#check Equilibrium.Fast.correct
#check Equilibrium.Fast.search_cost
#check Equilibrium.Fast.lengths
#check Equilibrium.Fast.theorem2

-- One Boolean choice per row and a weak rational linear program
#check Equilibrium.Certificates.general_iff
#check Equilibrium.Certificates.separable_iff
#check Equilibrium.Certificates.hidden_iff
#check Equilibrium.Certificates.general_width
#check Equilibrium.Certificates.sep_width
#check Equilibrium.Certificates.LP.Fits.encode
#check Equilibrium.Certificates.polynomial_packet
#check Equilibrium.Certificates.Fields.general_matrix
#check Equilibrium.Certificates.Fields.separable_matrix
#check Equilibrium.Certificates.Fields.cost_bound
#check Equilibrium.Certificates.Fields.work_bound
#check Equilibrium.Complexity.matrix_length
#check Equilibrium.Complexity.bit_bounds

-- Binary program and NP definitions with explicit computational hypotheses
#check Equilibrium.Complexity.Poly.trace
#check Equilibrium.Complexity.Poly.output_length
#check Equilibrium.Complexity.InNP.verifier_time
#check Equilibrium.Complexity.Reduces.trans
#check Equilibrium.Complexity.correct
#check Equilibrium.Complexity.inNP
#check Equilibrium.Complexity.Design.read
#check Equilibrium.Complexity.table_length
#check Equilibrium.Complexity.karp
#check Equilibrium.Complexity.classify

-- Exact integer price restriction in Theorem 4
#check Equilibrium.ThreeAgents.PairPrices.realize
#check Equilibrium.ThreeAgents.PairPrices.recover
#check Equilibrium.ThreeAgents.PairPrices.data
#check Equilibrium.ThreeAgents.PairPrices.replicated_data
#check Equilibrium.ThreeAgents.Verifier.Replication.general_replication
#check Equilibrium.Complexity.Strong.signed_low

-- Unconditional bounded-size binary lookup table reductions
#check Equilibrium.Complexity.Four.projection3
#check Equilibrium.Complexity.Strong.projection4Low
#check Equilibrium.Complexity.TwoGoods.projection4
#check Equilibrium.Complexity.TwoGoods.projection5
#check Equilibrium.Complexity.Multi.projection6
#check Equilibrium.Complexity.Hidden.projection9

-- Earlier implications with abstract implementation premises
#check Equilibrium.Complexity.Four.theorem3
#check Equilibrium.Complexity.Four.restricted3
#check Equilibrium.Complexity.TwoGoods.theorem4
#check Equilibrium.Complexity.Strong.strong4
#check Equilibrium.Complexity.TwoGoods.theorem5
#check Equilibrium.Complexity.Strong.strong5
#check Equilibrium.Complexity.Multi.theorem6
#check Equilibrium.Complexity.Multi.restricted6
#check Equilibrium.Complexity.Hidden.theorem9
#check Equilibrium.Complexity.Hidden.restricted9

-- Appendix Q.1 with constant incomes, integer bounds and exact triples
#check Equilibrium.ThreePartition.construct_market
#check Equilibrium.ThreePartition.groups_iff
#check Equilibrium.ThreePartition.constant_iff
#check Equilibrium.ThreePartition.supplies_bounded
#check Equilibrium.ThreePartition.proposition6_full

-- Uniform binary computation
#check Equilibrium.Complexity.Poly.single
#check Equilibrium.Complexity.Reduces.machine
#check Equilibrium.Complexity.InNP.machine
#check Equilibrium.Complexity.Stack.machine_correct
#check Equilibrium.Complexity.Stack.compilePartial
#check Equilibrium.Complexity.Stack.normalize
#check Equilibrium.Complexity.Poly.tabulate
#check Equilibrium.Complexity.Poly.iterate
#check Equilibrium.Complexity.PT.trajectory
#check Equilibrium.Complexity.Reader.reader_ok
#check Equilibrium.Complexity.Reader.tableReader

-- Exact arithmetic and compilation
#check Equilibrium.Complexity.BN.add
#check Equilibrium.Complexity.BN.sub
#check Equilibrium.Complexity.BN.mul
#check Equilibrium.Complexity.BN.div
#check Equilibrium.Complexity.BN.mod
#check Equilibrium.Complexity.BN.gcd
#check Equilibrium.Complexity.RQ.read
#check Equilibrium.Complexity.RQ.write
#check Equilibrium.Complexity.RQ.power
#check Equilibrium.Complexity.arithmetic
#check Equilibrium.Complexity.scaledDifference
#check Equilibrium.Complexity.compiler
#check Equilibrium.Complexity.membership

-- Uniform table generation and reduction
#check Equilibrium.Complexity.Nonuniform.counterexample
#check Equilibrium.Complexity.UniformD.prepare
#check Equilibrium.Complexity.Uniform.prepare
#check Equilibrium.Complexity.Uniform.prepareHigh
#check Equilibrium.Complexity.UniformK.prepare
#check Equilibrium.Complexity.UniformN.prepare
#check Equilibrium.Complexity.UniformD.reduce3
#check Equilibrium.Complexity.Uniform.reduce4
#check Equilibrium.Complexity.Uniform.reduce5
#check Equilibrium.Complexity.UniformK.reduce6
#check Equilibrium.Complexity.UniformN.reduce9

-- Final classifications with only source hardness and the LP solver
#check Equilibrium.Complexity.UniformD.theorem3
#check Equilibrium.Complexity.UniformD.restricted3
#check Equilibrium.Complexity.Uniform.theorem4
#check Equilibrium.Complexity.Uniform.strong4
#check Equilibrium.Complexity.Uniform.theorem5
#check Equilibrium.Complexity.Uniform.strong5
#check Equilibrium.Complexity.UniformK.theorem6
#check Equilibrium.Complexity.UniformK.restricted6
#check Equilibrium.Complexity.UniformN.theorem9
#check Equilibrium.Complexity.UniformN.restricted9

-- The three implementation obligations and the two final theorem bundles
#check Equilibrium.Complexity.implementations
#check Equilibrium.Complexity.classifications
#check Equilibrium.Complexity.restrictions
