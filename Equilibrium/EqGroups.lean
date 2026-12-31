import Equilibrium.ThreePartition
import Mathlib.Order.Interval.Finset.Fin

/-!
# Appendix Q.1. Equal-weight triples and nested targets

Add the full set and the empty set to the chain. Successive differences
then give all the groups, including the first and last. Conversely, unions
of the final groups produce the target chain in decreasing order.
-/
noncomputable section
namespace Equilibrium.ThreePartition
open Finset
open scoped Classical
variable {H : Type*} {m B : ℕ} {a : H → ℕ}

/-- A partition of all the items into exactly m+2 disjoint triples. -/
def Groups (a : H → ℕ) (m B : ℕ) : Prop :=
  ∃ S : Fin (m+2) → Finset H,
    (∀ h, ∃ i, h ∈ S i) ∧
    (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
    (∀ i, weight a (S i) = B ∧ (S i).card = 3)

variable [Fintype H]

private def extend (P : Fin (m+1) → Finset H) : ℕ → Finset H
  | 0 => univ
  | i+1 => if h : i < m+1 then P ⟨i,h⟩ else ∅

private theorem extend_anti (P : Fin (m+1) → Finset H)
    (hP : ∀ i j, i ≤ j → P j ⊆ P i) : Antitone (extend P) := by
  intro i j le
  cases i with
  | zero => exact subset_univ _
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [extend]
      split_ifs with hi hj hj
      · exact hP _ _ (Nat.le_of_succ_le_succ le)
      · omega
      · exact empty_subset _
      · exact empty_subset _

private theorem extend_weight (P : Fin (m+1) → Finset H)
    (hs : ∑ h, a h = (m+2)*B)
    (hw : ∀ i, weight a (P i) = (m+1-i.val)*B) (j : ℕ) :
    weight a (extend P j) = (m+2-j)*B := by
  cases j with
  | zero => exact hs
  | succ j =>
    rw [extend]
    split
    · rw [hw]
      simp
    · rw [Nat.sub_eq_zero_of_le (by omega : m+2 ≤ j+1)]
      simp [weight]

private def pieces (P : Fin (m+1) → Finset H) (i : Fin (m+2)) :=
  extend P i.val \ extend P (i.val+1)

private theorem cover (P : Fin (m+1) → Finset H) (h : H) :
    ∃ i, h ∈ pieces P i := by
  have step (k : ℕ) (le : k ≤ m+2) (out : h ∉ extend P k) :
      ∃ i, h ∈ pieces P i := by
    induction k with
    | zero => exact (out (mem_univ h)).elim
    | succ k ih =>
      by_cases inside : h ∈ extend P k
      · exact ⟨⟨k,le⟩,mem_sdiff.mpr ⟨inside,out⟩⟩
      · exact ih (by omega) inside
  exact step (m+2) le_rfl (by simp [extend])

private theorem separate (P : Fin (m+1) → Finset H)
    (hP : ∀ i j, i ≤ j → P j ⊆ P i) (i j : Fin (m+2)) (ne : i ≠ j) :
    Disjoint (pieces P i) (pieces P j) := by
  have sep (s t : Fin (m+2)) (lt : s < t) : Disjoint (pieces P s) (pieces P t) := by
    refine disjoint_left.mpr (fun h hs ht => ?_)
    have sub : extend P t.val ⊆ extend P (s.val + 1) := extend_anti P hP lt
    exact (mem_sdiff.mp hs).2 (sub (mem_sdiff.mp ht).1)
  exact (lt_or_gt_of_ne ne).elim (sep i j) (fun h => (sep j i h).symm)


variable (D : Target a (Fin (m+1)))

/-- The targets (m+1)B, mB, ..., B are realizable by a nested chain
exactly when the original items can be partitioned into triples of weight B. -/
theorem groups_iff (hC : ∀ i, D.C i = (m+1-i.val)*B)
    (hs : ∑ h, a h = (m+2)*B) (hB : 0 < B)
    (ha : ∀ h, B < 4*a h ∧ 2*a h < B) :
    Nested D ↔ Groups a m B := by
  constructor
  · rintro ⟨P,hw,hP⟩
    refine ⟨pieces P,cover P,separate P hP,fun i => ?_⟩
    have e := extend_weight P hs (fun j => (hw j).trans (hC j))
    have sub : extend P (i.val+1) ⊆ extend P i.val :=
      extend_anti P hP (Nat.le_succ _)
    apply triple sub hB _ ha
    rw [e,e,show m+2-i.val = (m+2-(i.val+1))+1 by omega,Nat.succ_mul]
  · rintro ⟨S,_,disj,hw⟩
    refine ⟨fun i => (Ioi i.castSucc).biUnion S,?_,?_⟩
    · intro i
      rw [hC,weight,sum_biUnion (fun j _ k _ ne => disj j k ne)]
      have eq (j) : (∑ h ∈ S j, a h) = B := (hw j).1
      simp only [eq,sum_const,smul_eq_mul,Fin.card_Ioi,Fin.coe_castSucc]
      rfl
    · intro i j le h hh
      obtain ⟨k,hk,hmem⟩ := mem_biUnion.mp hh
      have le' : i.castSucc ≤ j.castSucc := le
      exact mem_biUnion.mpr ⟨k,mem_Ioi.mpr (le'.trans_lt (mem_Ioi.mp hk)),hmem⟩

/-- The market criterion of Proposition 6 for the equal-target gaps. -/
theorem market_groups_iff (hC : ∀ i, D.C i = (m+1-i.val)*B)
    (hs : ∑ h, a h = (m+2)*B) (hB : 0 < B)
    (ha : ∀ h, B < 4*a h ∧ 2*a h < B)
    (ord : ∀ i j, prices D i < prices D j ↔ before i j) :
    MarketPass D ↔ Groups a m B := by
  have pos (h : H) : 0 < a h := by have := (ha h).1; omega
  exact (proposition6 D pos ord).trans (groups_iff D hC hs hB ha)

end Equilibrium.ThreePartition
