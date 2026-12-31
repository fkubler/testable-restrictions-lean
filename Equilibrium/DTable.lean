import Equilibrium.DFormula
import Equilibrium.UniformDRank

/-! Composition for the two-consumer, four-good reduction. -/
namespace Equilibrium.Complexity.UniformD
open Reductions.D.Replication (Goods)

theorem prepare (n : ℕ) : Prepare (design n) .general := by
  apply blocksPrepare
  intro X x v c hv hc t ht l hl b
  exact formulaPT (fun i => rankings (form (c i) (l i) b))
    (fun i => atDate (form (c i) (l i) b) (t i)) n
    (ht.ranks hv hc hl b) (ht.caps hv hc hl b) (ht.tops l b)

theorem reduce3 (n : ℕ) : Reduces sat (market Bool (Goods n) .general) :=
  karp _ _ (locality n) (faithful n) Reader.tableReader (prepare n)

theorem theorem3 (n : ℕ) (satHard : Hard sat) (lp : PolynomialLP) :
    Complete (market Bool (Goods n) .general) :=
  complete_of satHard (reduce3 n) (membership _ _ _ lp)

theorem restricted3 (n : ℕ) (satHard : Hard sat) (lp : PolynomialLP) :
    Complete (restricted .general (UnitMarket (H := Bool) (S := Goods n))) :=
  on_subset (locality n) (faithful n) _ (fun _ _ G =>
    ⟨(synthesize G n).hw,fun _ _ => rfl⟩) satHard lp Reader.tableReader (prepare n)
      (compiler _ _ _)

end Equilibrium.Complexity.UniformD
