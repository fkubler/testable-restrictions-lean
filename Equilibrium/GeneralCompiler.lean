import Equilibrium.Loops
import Equilibrium.AddressPT
import Equilibrium.EntryPT
import Equilibrium.TableReader
import Equilibrium.Strong

/-! No matrix-writing assumption or table-reading assumption remains in
the general model. The same program works for arbitrary finite sizes. -/
namespace Equilibrium.Complexity
open MatrixOrder GeneralEntry

theorem general_copy : CopyBuilder := by
  apply copy_of_cells
  intro Y y u hu r j hr hj
  obtain ⟨hh,ht,hs,hl,hz⟩ := parse
  exact entryPT hr hj
    (guessPT hr (pt_lift hz u hu) (pn_lift hh u hu) (pn_lift ht u hu) (pn_lift hs u hu))
    (readPT (pt_lift hl u hu)) (pn_lift hh u hu) (pn_lift hs u hu)

theorem general_compiler (H S : Type) [Fintype H] [Fintype S] : Compiler H S .general :=
  GeneralEntry.compiler general_copy

theorem general_np (H S : Type) [Fintype H] [Fintype S] [Nonempty S] (lp : PolynomialLP) :
    InNP (market H S .general) :=
  inNP _ lp (general_compiler _ _)

open Reductions.D.Replication (Goods)
theorem general_four (n : ℕ) (satHard : Hard sat) (lp : PolynomialLP)
    (build : Prepare (Four.design n) .general) :
    Complete (restricted .general (UnitMarket (H := Bool) (S := Goods n))) :=
  Four.restricted3 n satHard lp Reader.tableReader build (general_compiler _ _)

theorem general_three (k n : ℕ) (satHard : Hard sat) (lp : PolynomialLP)
    (build : Prepare (Strong.lowDesign k n) .general) :
    Complete (restricted .general (Strong.Low k n)) :=
  Strong.strong4 k n satHard lp Reader.tableReader build (general_compiler _ _)

end Equilibrium.Complexity
