import Equilibrium.Market

/-! A finite closure certificate for Theorem 2. Iterating all arcs is used
for the proof of termination. No running-time claim about a queue or a sort
is implicit in this formulation. -/

noncomputable section
namespace Equilibrium
open scoped Classical
variable {T : Type*} [Fintype T]

namespace System
variable (G : System T)

def expand (S : Finset (Bound T)) :=
  S ∪ G.vertices.filter (fun b => ∃ a ∈ S, G.edge a b)

def flood : ℕ → Finset (Bound T)
  | 0 => Finset.univ.image G.start
  | n+1 => G.expand (flood n)

theorem grows (k : ℕ) : G.flood k ⊆ G.flood (k+1) :=
  Finset.subset_union_left

theorem included (k : ℕ) : G.flood k ⊆ G.vertices := by
  induction k with
  | zero =>
    intro x h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact G.memStart i
  | succ k ih =>
    exact Finset.union_subset ih (Finset.filter_subset _ _)

theorem stationary (k : ℕ) (hk : k ≤ G.vertices.card) :
    G.flood k = G.flood (k+1) ∨ k+1 ≤ (G.flood (k+1)).card := by
  induction k with
  | zero | succ =>
    all_goals
      first
      | rename_i k ih
        rcases ih (by omega) with he|hl
        · left
          exact congrArg G.expand he
        · by_cases h : G.flood (k+1) = G.flood (k+1+1)
          · exact .inl h
          · have hh := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨G.grows (k+1),h⟩)
            exact .inr (by omega)
      | by_cases h : G.flood 0 = G.flood 1
        · exact .inl h
        · have hh := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨G.grows 0,h⟩)
          exact .inr (by omega)

theorem stable : G.flood G.vertices.card = G.expand (G.flood G.vertices.card) := by
  rcases G.stationary G.vertices.card le_rfl with h|h
  · exact h
  · have := Finset.card_le_card (G.included (G.vertices.card+1))
    omega

theorem flood_iff (b : Bound T) : b ∈ G.flood G.vertices.card ↔ G.marked b := by
  constructor
  · have sound (n : ℕ) (x : Bound T) (h : x ∈ G.flood n) : G.marked x := by
      induction n generalizing x with
      | zero =>
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
        exact G.startMarked _
      | succ n ih =>
        rcases Finset.mem_union.mp h with hh|hh
        · exact ih _ hh
        obtain ⟨a,ha,he⟩ := (Finset.mem_filter.mp hh).2
        exact G.propagate (ih _ ha) he
    exact sound _ _
  · rintro ⟨t,hr⟩
    induction hr with
    | refl =>
      have h (n : ℕ) : G.start t ∈ G.flood n := by
        induction n with
        | zero => exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        | succ k ih => exact G.grows k ih
      exact h _
    | @tail a b _ hab ih =>
      rw [G.stable]
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hab.2.1,a,ih,hab⟩)

theorem size : G.vertices.card ≤ 2 * Fintype.card T + 2 * G.arcs.card := by
  unfold vertices
  apply (Finset.card_union_le _ _).trans
  apply (Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le).trans
  apply (Nat.add_le_add_right
    (Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le) _).trans
  have ha : (Finset.univ.image G.start).card ≤ Fintype.card T := Finset.card_image_le
  have hb : (Finset.univ.image G.stop).card ≤ Fintype.card T := Finset.card_image_le
  omega

end System

theorem Lines.arc_count (D : Lines T) :
    D.graph.arcs.card ≤ 4 * (Fintype.card T)^2 := by
  have bound (p : T × T) : (D.four p.1 p.2).card ≤ 4 := by
    unfold Lines.four
    dsimp only
    split
    · apply (Finset.card_insert_le _ _).trans
      apply Nat.add_le_add_right
      apply (Finset.card_insert_le _ _).trans
      apply Nat.add_le_add_right
      apply (Finset.card_insert_le _ _).trans
      simp
    · simp
  apply Finset.card_biUnion_le.trans
  apply (Finset.sum_le_sum (fun p _ => bound p)).trans
  simp [Fintype.card_prod, sq, Nat.mul_comm]

theorem Lines.vertex_count (D : Lines T) : D.graph.vertices.card ≤
    2 * Fintype.card T + 8 * (Fintype.card T)^2 := by
  have := D.arc_count
  apply D.graph.size.trans
  omega

/-- Finite version of the decision rule without a reachability predicate. -/
theorem Market.finite_test [Nonempty T] (M : Market T) :
    M.equilibrium ↔ ∀ i, M.lines.graph.stop i ∉
      M.lines.graph.flood M.lines.graph.vertices.card := by
  simp only [← M.theorem2, System.accepts, System.flood_iff]

end Equilibrium
