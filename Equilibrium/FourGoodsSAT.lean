import Equilibrium.Ranking
import Equilibrium.Restriction

/-! Composition of the three steps in Appendix D on the finite active dates. -/
namespace Equilibrium.Reductions.D
noncomputable section
open Node
variable {X C : Type} {F : C → Pos → X} {neg : C → Pos → Bool}
variable {L : Layout F neg}

theorem link_active {i j : Node X C} (h : Link L i j) : Active L i ∧ Active L j := by
  cases h with
  | attach i j => exact ⟨trivial,L.fits i j⟩
  | left _ _ h => exact ⟨lt_trans (Nat.lt_succ_self _) h,h⟩
  | mid _ _ h => exact ⟨h,h⟩
  | right _ _ h => exact ⟨h,h⟩

theorem active_edges (i j : Node X C) (h : Edge L i j) : Active L i ∧ Active L j := by
  rcases h with e|e|⟨c₁,c₂,rfl,rfl⟩
  · exact link_active e
  · exact (link_active e).symm
  · exact ⟨trivial,trivial⟩

namespace Lists
variable (D : Lists L)

def ordinals : Rankings (Subtype (Active L)) where
  rank a := D.rank a.val
  cap a := D.cap a.val
  pos a := D.pos _ a.property
  inject i a b h := Subtype.ext (D.inject _ _ a.property b.property i h)
  own a := D.own _ a.property
  top a := (D.last _ a.property).choose
  last a := (D.last _ a.property).choose_spec

theorem encode : (∃ x, Feasible D.ordinals.economy x ∧ GARP D.ordinals.economy x) ↔
    ∃ v, Sat F neg v := by
  rw [← graph_iff L, ← colorable_subtype _ _ (active_edges (L := L))]
  apply D.ordinals.four_goods (fun a => D.level a.val)
  · intro a b h
    obtain ⟨ne,hit⟩ := D.sub _ _ h
    exact ⟨fun e => ne (congrArg Subtype.val e),hit⟩
  · intro a b h hn
    exact D.drop _ _ a.property b.property ⟨fun e => h.1 (Subtype.ext e),h.2⟩ hn
  · intro a b h hl
    exact D.rise _ _ h hl


theorem finite_dates (D : Lists L) : Finite (Subtype (Active L)) := by
  have bound (t : Node X C) (ht : Active L t) : D.rank t 0 < 2 * D.K + 1 := by
    cases t with
    | aux x n =>
      have := D.bb x n ht
      change 3*D.B x n + 1 < _
      omega
    | p x n =>
      change n+1 < L.length x at ht
      have := D.bb x n (by omega)
      change 3*D.B x n + 3 < _
      omega
    | q x n =>
      change n+1 < L.length x at ht
      have := D.bb x n (by omega)
      change 3*D.B x n + 2 < _
      omega
    | occ i j =>
      have := D.ob i
      cases j
      · change D.K + 3*D.O i + 1 < _; omega
      · change D.K + 3*D.O i + 3 < _; omega
      · change D.K + 3*D.O i + 2 < _; omega
  let f : Subtype (Active L) → Fin (2*D.K+1) :=
    fun t => ⟨D.rank t.val 0,bound _ t.property⟩
  exact Finite.of_injective f (fun a b he =>
    Subtype.ext (D.inject _ _ a.property b.property 0 (congrArg Fin.val he)))

end Lists

open Reduction

variable [Fintype X] [Fintype C]
def pathSystem (G : C → Pos → X × Bool) :=
  (lists_exist (mono G) (fun _ _ => false)).choose
def rankingSystem (G : C → Pos → X × Bool) : Lists (pathSystem G) :=
  Classical.choice (lists_exist (mono G) (fun _ _ => false)).choose_spec

/-- A finite economy defined from any signed 3-SAT sample. The construction
requires no hypotheses about the satisfiability or coloring of the sample. -/
theorem signed_to_four_goods (G : C → Pos → X × Bool) :
    Finite (Subtype (Active (pathSystem G))) ∧
    ((∃ x, Feasible (rankingSystem G).ordinals.economy x ∧
      GARP (rankingSystem G).ordinals.economy x) ↔ Selection.ThreeSAT G) := by
  refine ⟨(rankingSystem G).finite_dates,?_⟩
  rw [(rankingSystem G).encode,← monotone_iff]
  rfl

end
end Equilibrium.Reductions.D
