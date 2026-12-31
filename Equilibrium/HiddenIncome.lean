import Equilibrium.Gluing
import Equilibrium.MoreStates
import Equilibrium.Occupancy
import Equilibrium.Exclusion

/-!
# Theorem 9, all fixed dimensions

The number of agents is 2+k and the number of states is 3+n. The auxiliary
dates use a separate person per date. The proof allows zero individual
purchases at inactive dates, with strictly positive aggregate supplies.
-/

namespace Equilibrium.Reductions.N.Large
noncomputable section
open CommonBeliefs Reduction
variable {X C : Type} [Fintype X] [Fintype C]

abbrev States (n : ℕ) := Pos ⊕ Fin n
def a (n : ℕ) : States n := .inl .a
def b (n : ℕ) : States n := .inl .b
def c (n : ℕ) : States n := .inl .c

def mainP (F : C → Pos → X) (n : ℕ) :=
  Add.price (n := n) F (scale number) (level X C)
def mainW (F : C → Pos → X) (n : ℕ) :=
  Add.supply (n := n) F (scale number) (level X C)
def prices (F : C → Pos → X) (k n : ℕ) :=
  Sum.elim (mainP F n) (extraP (a n) (b n) (c n) k)
def stock (F : C → Pos → X) (k n : ℕ) :=
  Sum.elim (mainW F n) (extraW (a n) (b n) (c n) k (epsilon X C k))

variable (F : C → Pos → X) (k n : ℕ)

theorem level_pos : 0 < level X C := zero_lt_one.trans level_large

theorem positive (t : Node X C ⊕ Fin k) (i : States n) :
    0 < prices F k n t i ∧ 0 < stock F k n t i := by
  cases t with
  | inl t => exact Add.positive scale_pos level_pos t i
  | inr j => exact ⟨extraP_pos _ _ _ _ j i,
      extraW_pos _ _ _ _ (epsilon_bounds k).1 j i⟩

theorem strict_order (t : Node X C ⊕ Fin k) (i j : States n) (ne : i ≠ j) :
    (prices F k n t i < prices F k n t j ∧ stock F k n t j < stock F k n t i) ∨
    (prices F k n t j < prices F k n t i ∧ stock F k n t i < stock F k n t j) := by
  cases t with
  | inl t => exact Add.strict_order scale_pos (separated number_inj) level_pos big t i j ne
  | inr t =>
    obtain ⟨he,hl⟩ := epsilon_bounds (X := X) (C := C) k
    have order := extra_order (a n) (b n) (c n) k he hl t
    have inj := extraP_injective (a n) (b n) (c n) k t
    rcases lt_or_gt_of_ne (inj.ne ne) with h|h
    · exact .inl ⟨h,(order i j).mpr h⟩
    · exact .inr ⟨h,(order j i).mpr h⟩

theorem feasibility :
    Feasible (People k) (prices F k n) (stock F k n) ↔ Satisfiable F := by
  obtain ⟨he,hl⟩ := epsilon_bounds (X := X) (C := C) k
  have hp (t i) : 0 < mainP F n t i := (positive F k n (.inl t) i).1
  constructor
  · rintro ⟨x,nn,clear,hs⟩
    have cheap (t) : ∃ i, 2 * mainP F n t i ≤ mainP F n t (a n) ∧ mainW F n t i ≤ 13 := by
      obtain ⟨i,h⟩ := gap F t
      exact ⟨.inl i,h⟩
    have hab : a n ≠ b n := by simp [a,b]
    have hac : a n ≠ c n := by simp [a,c]
    have hbc : b n ≠ c n := by simp [b,c]
    obtain ⟨f,inj,bd⟩ := CommonBeliefs.exclusion he hl hab hac hbc cheap hp x nn clear hs
    refine recover scale_pos (small k) (fun h t i => x h (.inl t) (.inl i))
      (fun h t i => nn _ _ _) (fun t i => clear (.inl t) (.inl i)) ?_ f inj bd
    intro h
    obtain ⟨u,hu,rule⟩ := hs h
    exact ⟨fun t => u (.inl t),fun t => hu _,fun t i s j =>
      rule (.inl t) (.inl i) (.inl s) (.inl j)⟩
  · intro hv
    have hq := extraP_pos (a n) (b n) (c n) k
    have hw := extraW_pos (a n) (b n) (c n) k he
    refine glue hp hq (Add.accept scale_pos (separated number_inj) level_pos big hv) ?_
    apply (theorem8_suff le_rfl hq (fun t i => (hw t i).le)).mpr
    exact fun t i j => (extra_order _ _ _ _ he hl t i j).mp

/-- Two plus k consumers and three plus n states. Uniform probabilities.
Both directions use actual expected utility maximization. -/
theorem signed_to_all_dimensions (G : C → Pos → X × Bool) (k n : ℕ) :
    Rational (People k) (fun t i => prices (mono G) k n t i / Fintype.card (States n))
      (fun _ => 1 / Fintype.card (States n)) (stock (mono G) k n) ↔ Selection.ThreeSAT G := by
  letI : Nonempty (States n) := ⟨a n⟩
  exact (uniform_iff (fun t i => (positive (mono G) k n t i).1)).trans
    ((feasibility (mono G) k n).trans (monotone_iff G))

theorem dimensions : Fintype.card (People k) = 2+k ∧ Fintype.card (States n) = 3+n := by
  simp [People,States,Fintype.card_sum,pos_card]

end
end Equilibrium.Reductions.N.Large
