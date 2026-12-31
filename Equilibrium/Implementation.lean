import Equilibrium.SingleMachine
import Equilibrium.DTable
import Equilibrium.UniformRestrictions

/-!
# Uniform complexity results

This is the short entry point. The first theorem has no complexity
hypotheses. The second takes only the source and LP results as arguments.
All five families use the original sample, formula, lookup and LP encodings.
-/
namespace Equilibrium.Complexity

/-- All three implementation obligations, for arbitrary fixed market
dimensions and for every formula size. -/
theorem implementations :
    TableReader ∧
    (∀ (H S : Type) [Fintype H] [Fintype S] (m : Model), Compiler H S m) ∧
    (∀ n, Prepare (UniformD.design n) .general) ∧
    (∀ k n, Prepare (Uniform.design k n) .general) ∧
    (∀ k eu strict, Prepare (Uniform.highDesign k) (.separable eu strict)) ∧
    (∀ k n eu strict, Prepare (UniformK.design k n) (.separable eu strict)) ∧
    (∀ k n, Prepare (UniformN.design k n) .hidden) :=
  ⟨Reader.tableReader,compiler,UniformD.prepare,Uniform.prepare,Uniform.prepareHigh,
    UniformK.prepare,UniformN.prepare⟩

open Reductions (Pos)
open Reductions.N.Large (People States)

/-- For Theorems 3, 4, 5, 6 and 9, respectively. -/
theorem classifications (source : Complete sat) (lp : PolynomialLP) :
    (∀ n, Complete (market Bool (Reductions.D.Replication.Goods n) .general)) ∧
    (∀ k n, Complete (market (TwoGoods.Agents k)
      (ThreeAgents.Verifier.Replication.Goods n) .general)) ∧
    (∀ k eu strict, Complete (market (TwoGoods.Agents k) Bool (.separable eu strict))) ∧
    (∀ k n eu strict, Complete (market (Bool ⊕ Fin k) (Pos ⊕ Fin n) (.separable eu strict))) ∧
    (∀ k n, Complete (market (People k) (States n) .hidden)) :=
  ⟨fun n => UniformD.theorem3 n source.2 lp,
    fun k n => Uniform.theorem4 k n source.2 lp,
    fun k eu strict => Uniform.theorem5 k eu strict source.2 lp,
    fun k n eu strict => UniformK.theorem6 k n eu strict source.2 lp,
    fun k n => UniformN.theorem9 k n source.2 lp⟩

/-- Restricted forms, including polynomial bounds on integer data for
the two three-agent constructions. Source hardness suffices throughout. -/
theorem restrictions (source : Hard sat) (lp : PolynomialLP) :
    (∀ n, Complete (restricted .general
      (UnitMarket (H:=Bool) (S:=Reductions.D.Replication.Goods n)))) ∧
    (∀ k n, Complete (restricted .general (Strong.Low k n))) ∧
    (∀ k eu strict, Complete (restricted (.separable eu strict) (Strong.High k))) ∧
    (∀ n eu strict, Complete (restricted (.separable eu strict)
      (UnitMarket (H:=Bool ⊕ Fin 0) (S:=Pos ⊕ Fin n)))) ∧
    (∀ k n, Complete (restricted .hidden (Hidden.Inverse (H:=People k) (S:=States n)))) :=
  ⟨fun n => UniformD.restricted3 n source lp,
    fun k n => Uniform.strong4 k n source lp,
    fun k eu strict => Uniform.strong5 k eu strict source lp,
    fun n eu strict => UniformK.restricted6 n eu strict source lp,
    fun k n => UniformN.restricted9 k n source lp⟩

end Equilibrium.Complexity
