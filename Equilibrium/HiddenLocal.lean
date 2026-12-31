import Equilibrium.HiddenVerifier
import Equilibrium.RankLocal

/-!
# Appendix N. One signed literal suffices per observation

Extra dates and anchors are fixed. At a partner or occurrence date, only
the literal indicated by that date can affect the group labels. The
monotone transformation maps each such address to at most one signed input.
-/

namespace Equilibrium.Reductions.N.Large.Q.HiddenLocal
noncomputable section
open Reduction
open D.RankLocal (source mono_local)
variable {X C : Type} {k : ℕ}

abbrev SignedDate (X C : Type) (k : ℕ) := Date (Copy X C) (Row X C) k

/-- This address is independent of every literal in the formula. -/
def query : SignedDate X C k → Option (C × Pos)
  | .inl (.anchor _) | .inr _ => none
  | .inl (.partner i j) | .inl (.occ i j) => source i j

variable (G G' : C → Pos → X × Bool)

theorem local_group (t : Node (Copy X C) (Row X C))
    (h : ∀ i j, query (k := k) (.inl t) = some (i,j) → G i j = G' i j) :
    ∀ l, group (mono G) t l = group (mono G') t l := by
  intro l
  cases t with
  | anchor _ => cases l <;> rfl
  | partner i j | occ i j =>
    have e := mono_local G G' i j h
    cases l <;> simp only [group,e]

variable [Fintype X] [Fintype C]

theorem local_data (n : ℕ) (t : SignedDate X C k)
    (h : ∀ i j, query t = some (i,j) → G i j = G' i j) :
    (∀ i, price (mono G) k n t i = price (mono G') k n t i) ∧
    (∀ i, supply (mono G) k n t i = supply (mono G') k n t i) := by
  cases t with
  | inr _ => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | inl t =>
    have e := local_group G G' (k := k) t h
    constructor
    · intro i
      cases i <;> simp only [price,raw,e]
    · intro i
      cases i <;> simp only [supply,e]

end
end Equilibrium.Reductions.N.Large.Q.HiddenLocal
