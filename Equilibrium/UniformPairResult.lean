import Equilibrium.UniformPairWitness
import Equilibrium.UniformPairExtract
import Equilibrium.UniformPairSizes

/-! Theorem 4 for explicit numberings. All choices of code satisfying the
positive, injective and bounded hypotheses give the same decision. -/

namespace Equilibrium.ThreeAgents.UniformPair
open Reductions
open Verifier (Signed fromSAT convert_iff)
open Verifier.Replication (prices supplies incomes positive_prices general_replication)

variable {X C : Type} [Fintype X] [Fintype C] [Numbering X C]

theorem signed_low (G : Signed X C) [Nonempty (Date X C)] (k n : ℕ) :
    Selection.ThreeSAT G ↔ Certificates.General (prices n price)
      (supplies n (stock (fromSAT G) (Fin k)))
      (incomes n (money (fromSAT G) (Fin k)))
      (positive_prices n price_pos) := by
  rw [general_replication,convert_iff]
  exact ⟨realize _ _,recover _ _⟩

end Equilibrium.ThreeAgents.UniformPair

