import Equilibrium.SeparableSize
import Equilibrium.RankLocal

/-!
# Appendix K. One signed literal per rational observation

The sector names at an occurrence and its partner depend on the same
entry of the monotone clause. Other dates use fixed labels. The shared
monotone transformation maps each such entry to at most one signed literal.
-/

namespace Equilibrium.Reductions.K.More.Encoded
noncomputable section

variable {X C : Type}

/-- The address is independent of the literals, number of extra agents,
number of extra goods and utility assumptions. -/
def query : Dates X C → Option (C × Pos)
  | .occ i j | .partner i j => D.RankLocal.source i j
  | .aux _ _ | .mate _ _ | .bridge _ _ | .anchor _ _ => none

theorem local_sector (t : Dates X C) (G G' : C → Pos → X × Bool)
    (h : ∀ i j, query t = some (i,j) → G i j = G' i j) :
    sector (Reduction.mono G) t = sector (Reduction.mono G') t := by
  funext k
  cases t with
  | occ i j | partner i j =>
    have e := D.RankLocal.mono_local G G' i j h
    cases k <;> simp only [sector,e]
  | _ => cases k <;> rfl

theorem local_permutation (t : Dates X C) (G G' : C → Pos → X × Bool)
    (h : ∀ i j, query t = some (i,j) → G i j = G' i j) :
    physical (Reduction.mono G) t = physical (Reduction.mono G') t := by
  apply Equiv.ext
  intro k
  change good (sector (Reduction.mono G) t k) = good (sector (Reduction.mono G') t k)
  rw [local_sector t G G' h]

/-- These two components are independent of every literal. -/
def incomeAt (H L : Type) [Fintype H] [Fintype L] (_ : C → Pos → X × Bool)
    (t : Dates X C) (a : Bool ⊕ H) := incomes L a t

def weightAt (L : Type) [Fintype L] (eu : Bool) (_ : C → Pos → X × Bool)
    (t : Dates X C) (i : Pos ⊕ L) := weights eu t i

variable [Fintype X] [Fintype C]

/-- All four vectors of the observation are determined by the single
answer at the indicated address, or by the date alone when it is absent. -/
theorem local_data (H L : Type) [Fintype H] [Fintype L] (eu : Bool)
    (t : Dates X C) (G G' : C → Pos → X × Bool)
    (h : ∀ i j, query t = some (i,j) → G i j = G' i j) :
    (∀ i : Pos ⊕ L, prices (Reduction.mono G) t i = prices (Reduction.mono G') t i) ∧
    (∀ i : Pos ⊕ L, supplies (Reduction.mono G) H t i = supplies (Reduction.mono G') H t i) ∧
    (∀ a, incomeAt H L G t a = incomeAt H L G' t a) ∧
    (∀ i, weightAt L eu G t i = weightAt L eu G' t i) := by
  have hs := local_sector t G G' h
  have hp := local_permutation t G G' h
  refine ⟨?_,?_,fun _ => rfl,fun _ => rfl⟩
  · intro i
    cases i <;> simp only [prices,untaxed,hp,hs]
  · intro i
    cases i <;> simp only [supplies,original,untaxed,hp,hs]

end
end Equilibrium.Reductions.K.More.Encoded
