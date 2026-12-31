# Uniform polynomial-time implementations

The three implementation obligations are proved together in [Implementation.lean](Equilibrium/Implementation.lean). Run `lake env lean CheckUniform.lean` after building the project or read [CheckUniform.txt](verification/CheckUniform.txt). The essential commands are shown below.

```lean
import Equilibrium.Implementation
open Equilibrium.Complexity
#check implementations
#check classifications
#check restrictions
#print axioms implementations
#print axioms classifications
#print axioms restrictions
```

`implementations` has no complexity premises. It proves `TableReader`, `Compiler H S m` for every model and all finite types of agents and goods, and `Prepare` for each of five explicitly indexed reduction families. The classifications use the original binary computation model and the original market predicates. The reductions use new choices of date order, integer codes and scale factors. These choices matter for the proof of uniformity.

`classifications` takes `Complete sat` and `PolynomialLP`. Its proof uses only the hardness part of 3-SAT completeness. `restrictions` and the individual classification theorems use `Hard sat` directly. The LP assumption is a polynomial-time feasibility test for dense rational matrices with real unknowns. It supplies no market-specific computation. Both assumptions refer to the encodings and machine model in [Complexity.lean](Equilibrium/Complexity.lean).

## What was proved

All names in this table are under `Equilibrium.Complexity`. Set `k = n = 0` for the smallest dimensions. The two Boolean arguments to the separable models select state-independent expected utility and strict concavity.

| Paper | Polynomial-time map from signed 3-SAT | Full problem | Restricted problem |
|---|---|---|---|
| 3 | `UniformD.reduce3` | `UniformD.theorem3` | `UniformD.restricted3` gives two consumers with unit incomes, positive supplies and $4+n$ goods. |
| 4 | `Uniform.reduce4` | `Uniform.theorem4` | `Uniform.strong4` gives $3+k$ consumers and $2+n$ goods, positive bounded integers and prices $(1,1,\dots,1)$ or $(2,1,\dots,1)$. |
| 5 | `Uniform.reduce5` | `Uniform.theorem5` | `Uniform.strong5` gives $3+k$ consumers, two goods, positive bounded integers and relative prices 2 and 10. |
| 6 | `UniformK.reduce6` | `UniformK.theorem6` | `UniformK.restricted6` gives two consumers with unit incomes, positive supplies and $3+n$ goods. The full problem includes $2+k$ consumers. |
| 9 | `UniformN.reduce9` | `UniformN.theorem9` | `UniformN.restricted9` gives $2+k$ consumers and $3+n$ states, hidden incomes, positive supplies and strict inverse ordering of prices and supplies. |

Each `reduce` theorem is unconditional. The proofs of membership in NP use only the LP solver. The claims concern the specified models on valid encodings, including fixed uniform probabilities in the common-belief classifications. The machines have polynomial clocks on every binary input. Their economic output specifications apply to well-formed instances. The model fixes the market dimensions before choosing the reduction program. The program works for arbitrary formula sizes.

## One machine for all input sizes

[Stack.lean](Equilibrium/Stack.lean) describes commands on a finite collection of binary stacks. [StackMachine.lean](Equilibrium/StackMachine.lean) compiles commands into finite control. One instruction reads the top of each stack and may push a bit, pop or leave that stack unchanged. [StackClock.lean](Equilibrium/StackClock.lean) enforces a polynomial cutoff on untrusted inputs. A trace proof on valid inputs suffices to obtain a total polynomial-time program.

[SingleMachine.lean](Equilibrium/SingleMachine.lean) proves `Poly.single`. Even if a construction uses a finite composition of polynomial-time programs, there is a single machine with a polynomial clock computing the same word function on every input. `Reduces.machine` and `InNP.machine` give this form directly for reductions and verifiers.

A statement `PT x f` asserts that a single polynomial-time word function maps every `x i` to `f i`. The index `i` describes a valid case and is unavailable to the program. The forms `PN` and `BN` request a unary or binary natural number as output. [StackTabulate.lean](Equilibrium/StackTabulate.lean) handles loops over unary indices. [StackIter.lean](Equilibrium/StackIter.lean) handles repeated updates with a bound on the size of intermediate words. Each loop has a proof of its time or size bound.

## Reading the table

[TableReader.lean](Equilibrium/TableReader.lean) implements the original `TableReader`. The reader copies the header, decodes each optional clause address, obtains the relevant literal and appends the stored response for its variable and sign. For a missing address, the default response suffices. The reader works for arbitrary tables of the specified type. The proof of `Reader.reader_ok` bounds the valid trace by $128(L+1)^2$ command steps for paired input length $L$. This is the bound for reading an already encoded table. It excludes generating the table and the extra clock mechanism.

## Why the table generator needs its own proof

The earlier lookup bounds have quantifier order $`\forall v,c\,\exists L_{v,c}`$. A uniform generator requires a single program outside the dimension quantifiers. [Nonuniform.lean](Equilibrium/Nonuniform.lean) proves that the difference is substantive. `Nonuniform.counterexample` changes a redundant query in a way that preserves the entire sample and the polynomial table bound. Diagonalizing against generators yields a family with no `Prepare` proof because it has no such program.

The positive results choose explicit indices and build the table. [UniformOrder.lean](Equilibrium/UniformOrder.lean) transports an explicit listing through the abstract finite enumeration in the design. The equality `order_list` removes the abstract enumeration from the word that the machine has to generate. The new families have their own locality and economic equivalence proofs. The original size proofs remain available for the earlier families. No claim is needed about computing the particular arbitrary enumerations used there.

| Generator | How a row is computed |
|---|---|
| [DTable.lean](Equilibrium/DTable.lean) | Dense variable and clause indices, consecutive path slots, explicit choices of the top good, and the rank and cap values used in the four-good formulas. The attachment test is a comparison of computed indices. |
| [IntegralTables.lean](Equilibrium/IntegralTables.lean) | Four blocks cover variable, auxiliary, clause and link dates. A signed label has an explicit integer code. For each block, position and input sign, the permutation of the three agents is fixed. Both price systems use the same enumeration. |
| [KTable.lean](Equilibrium/KTable.lean) | The sector determines a power of two with a unary-computable exponent. The proof includes normalization by the budget and the goods and consumers added to the base construction. |
| [NTable.lean](Equilibrium/NTable.lean) | A dense numbering respects the tier order of the groups. Prices and supplies use powers of 200 and the separately indexed extra observations. |

Each cell is evaluated for both signs of every possible variable. [CellPT.lean](Equilibrium/CellPT.lean) proves that the resulting words, including lengths and delimiters, can be written in polynomial time. `Design.read` then proves that applying this table to the actual formula gives exactly its economic sample.

## Writing the LP

[MatrixOrder.lean](Equilibrium/MatrixOrder.lean) spells out the orders of variables, rows and choices. It proves that the emitted matrix agrees with the economic verifier up to row and column permutations. [GeneralCompiler.lean](Equilibrium/GeneralCompiler.lean) covers the general model by writing constants and signed copies of indexed data. [SepCompiler.lean](Equilibrium/SepCompiler.lean) treats the marginal comparisons and the observed and hidden income formats.

Uniform probabilities require the exact canonical field for $s(u-v)$, where $s$ counts goods or states. [BinaryOps.lean](Equilibrium/BinaryOps.lean) and [BinaryDiv.lean](Equilibrium/BinaryDiv.lean) implement arithmetic on binary natural numbers, including long division and Euclid's algorithm. [RationalPT.lean](Equilibrium/RationalPT.lean) represents a rational internally as $(a-b)/d$ with $d>0$. The writer compares the two naturals, removes the gcd from the magnitude and denominator, and emits the correct sign even at zero. [RationalMore.lean](Equilibrium/RationalMore.lean) adds reciprocal, division and controlled powers. Powers in the reductions have unary exponents and fixed bases, so the intermediate binary lengths are polynomially bounded.

[UniformCompiler.lean](Equilibrium/UniformCompiler.lean) discharges the arithmetic premise and proves `compiler` and `membership`. The implementation proofs establish existence and correctness of machines. The package does not include a command-line LP solver or an extracted data-analysis program.

