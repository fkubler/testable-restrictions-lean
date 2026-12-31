import Equilibrium.Indexed

/-!
# Appendix C, cost in the arithmetic and comparison RAM model

A constant-size record holds a date, an exact real cut and a flag.
Address operations, comparisons of two records, and arithmetic on given
prices or cuts take unit cost. Sorted lists for key lookup model arrays.
The arrays are shared across queries. A mark cell and an adjacency-list
header are directly indexed by a natural-number slot. Proof terms, size
proofs, and ghost counters are erased.

The linear scans are charged in batches. The nonlinear phases have
recurrence-based counters in SortCost, KeyIndex, and Worklist.
-/

noncomputable section
namespace Equilibrium.Fast
open scoped Classical
variable {T : Type*} [Fintype T] [LinearOrder T] (D : Lines T)

/-- One key search for each source and forbidden vertex and two per edge. -/
def queries := roots D ++ stops D ++ (edges D).map Prod.fst ++ (edges D).map Prod.snd
def lookupTime (l : List (Bound T)) := (l.map (fun x =>
    (KeyIndex.find before (sorted D) x).time)).sum
def lookupPeak : List (Bound T) → ℕ
  | [] => 0
  | x::xs => max (KeyIndex.find before (sorted D) x).space (lookupPeak xs)

theorem lookups (l : List (Bound T)) :
    lookupTime D l ≤ l.length * (16 * ((keys D).length.log2 + 1)) ∧
    lookupPeak D l ≤ 16 * ((keys D).length.log2 + 1) := by
  rw [← (perm D).length_eq]
  induction l with
  | nil => simp [lookupTime,lookupPeak]
  | cons a l ih =>
    rw [lookupPeak,List.length_cons,Nat.succ_mul]
    refine ⟨?_, max_le (KeyIndex.space_bound _ _ _) ih.2⟩
    rw [Nat.add_comm (l.length * _)]
    exact Nat.add_le_add (KeyIndex.time_bound _ _ _) ih.1

/-- Charging convention for scans. Fixed bundles of 128 RAM operations
cover setup, normalizing a date and producing its two endpoints, generating
up to four comparisons at an ordered pair, scanning a sorted record and
initializing a row, or linking a coded edge. This includes record moves,
date and equality tests, the stop scan and the final Boolean result.
The key comparisons in sorting and binary search are counted separately. -/
def scanUnits := 1 + Fintype.card T + (Fintype.card T)^2 + (keys D).length + (edges D).length
def time := 128 * scanUnits D + (SortCost.sort before (keys D)).time +
    lookupTime D (queries D) + (run D).steps
/-- Reserve 64 words per scan unit for input and temporary tables.
Sequential searches reuse their workspace. Even adding the peak spaces
of the other phases, instead of reusing them, suffices. -/
def words := 64 * scanUnits D + (SortCost.sort before (keys D)).space +
    lookupPeak D (queries D) + (run D).peak

theorem lengths :
    (edges D).length ≤ 2 * Fintype.card T + 12 * (Fintype.card T)^2 ∧
    (queries D).length = 2 * Fintype.card T + 2 * (edges D).length := by
  constructor
  · have a := (chain_length (sorted D)).trans ((perm D).length_eq.le.trans (keys_size D))
    have b := cross_size D
    rw [edges,sparse,List.length_append]
    omega
  · simp only [queries,roots,stops,List.length_map,List.length_append,Finset.length_toList,
      Finset.card_univ]
    omega

theorem search_cost :
    (run D).steps ≤ 16 * scanUnits D ∧ (run D).peak ≤ 16 * scanUnits D := by
  have h : 1 + (sources D).length + (space D).card +
      (∑ i ∈ space D, (row D i).length) ≤ scanUnits D := by
    have e : (∑ i ∈ space D, (row D i).length) ≤ (edges D).length := by
      exact (bucket_size (coded D) (space D)).trans (by simp [coded])
    simp only [scanUnits,sources,roots,List.length_map,Finset.length_toList,Finset.card_univ]
    have hs : (space D).card = (keys D).length := by
      rw [space, Finset.card_range, (perm D).length_eq]
    omega
  exact ⟨(Worklist.time_bound _ _ _ (closed_roots D) (closed_rows D)).trans
    (Nat.mul_le_mul_left 16 h), (Worklist.space_bound _ _ _ (closed_roots D)
      (closed_rows D)).trans (Nat.mul_le_mul_left 16 h)⟩


private theorem log_bound (n t : ℕ) (h : n ≤ 10*t^2) :
    n.log2 + 1 ≤ 6 * (t.log2 + 1) := by
  by_cases hn : n = 0
  · subst n
    have := Nat.log2_le_self 0
    omega
  have upper : t^2 ≤ (2^(t.log2 + 1))^2 := Nat.pow_le_pow_left Nat.lt_log2_self.le 2
  have lt : n.log2 < 4 + (t.log2+1)*2 := by
    rw [Nat.log2_lt hn, pow_add, pow_mul]
    exact lt_of_le_of_lt (h.trans (Nat.mul_le_mul_left 10 upper))
      (Nat.mul_lt_mul_of_pos_right (by decide : 10 < 2^4) (by positivity))
  omega

variable [ne : Nonempty T]
include ne

theorem size_bounds :
    let N := (Fintype.card T)^2
    scanUnits D ≤ 27*N ∧ (keys D).length ≤ 10*N ∧ (queries D).length ≤ 30*N := by
  dsimp only
  have ht := Fintype.card_pos (α := T)
  have he : Fintype.card T ≤ (Fintype.card T)^2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_left _ ht
  have h := keys_size D
  obtain ⟨a,b⟩ := lengths D
  unfold scanUnits
  omega

theorem bounds :
    time D ≤ 12000 * (Fintype.card T)^2 * ((Fintype.card T).log2 + 1) ∧
    words D ≤ 4000 * (Fintype.card T)^2 := by
  let N := (Fintype.card T)^2
  let L := (Fintype.card T).log2 + 1
  obtain ⟨hs,hk,hq⟩ := size_bounds D
  have ht : 1 ≤ N := by exact Nat.one_le_pow 2 _ Fintype.card_pos
  have h1 : (keys D).length + 1 ≤ 11 * N := by change (keys D).length ≤ 10*N at hk; omega
  have hl := log_bound _ _ hk
  have sc : (SortCost.sort before (keys D)).time ≤ 4224 * N * L := by
    apply (SortCost.time_bound _ _).trans
    apply (Nat.mul_le_mul (Nat.mul_le_mul_left 64 h1) hl).trans
    unfold L
    exact le_of_eq (by ring)
  obtain ⟨lt,ls⟩ := lookups D (queries D)
  have lc : lookupTime D (queries D) ≤ 2880 * N * L := by
    apply lt.trans
    apply (Nat.mul_le_mul hq (Nat.mul_le_mul_left 16 hl)).trans
    unfold N L
    exact le_of_eq (by ring)
  have ss := (SortCost.space_bound before (keys D)).trans (Nat.mul_le_mul_left 64 h1)
  have sl := ls.trans (Nat.mul_le_mul_left 16 (Nat.add_le_add_right (Nat.log2_le_self _) 1 |>.trans h1))
  have ⟨a,b⟩ := search_cost D
  change scanUnits D ≤ 27 * N at hs
  have nn : N ≤ N * L := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  change time D ≤ 12000 * N * L ∧ words D ≤ 4000 * N
  unfold time words
  simp only [Nat.mul_assoc] at sc lc ⊢
  constructor <;> omega

/-- Theorem 2 with explicit worst-case bounds for every T ≥ 1. -/
theorem theorem2 (M : Market T) :
    (accept M.lines = true ↔ M.equilibrium) ∧
    time M.lines ≤ 12000 * (Fintype.card T)^2 * ((Fintype.card T).log2 + 1) ∧
    words M.lines ≤ 4000 * (Fintype.card T)^2 :=
  ⟨economic M, bounds _⟩

end Equilibrium.Fast
