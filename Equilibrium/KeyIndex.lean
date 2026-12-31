import Equilibrium.Base

/-!
# Binary search in a sorted table that can contain duplicates

A list denotes the contents of an array slice. On a random-access machine
each slice is represented by its base address and length. Taking a slice
changes those two numbers, with no copying. Reading its length and indexing
are unit-cost operations. The running time below belongs to this model.
Lean's linked-list evaluator does not provide constant-time indexing.

A search follows a single path chosen by comparisons. It always finds the
same position for a given key, even if a sorted run has equal keys. All
incident edges may therefore refer to one canonical slot per distinct key.
-/

namespace Equilibrium.KeyIndex

structure Result where
  slot : ℕ
  time : ℕ
  space : ℕ

variable {α : Type*} (R : α → α → Prop) [DecidableRel R]

private def offset (k : ℕ) (r : Result) : Result :=
  ⟨k + r.slot, 14 + r.time, 6 + r.space⟩

/-- A nonempty step reserves fourteen operations for the midpoint,
test, probe, comparison branches, slice arithmetic and return. A recursive
call retains at most six words. Out-of-domain lookups have no specified
answer, but still obey the time and space bounds. -/
def find (L : List α) (x : α) : Result :=
  let m := L.length/2
  if h : m < L.length then
    let p := L[m]
    if R x p ∧ ¬ R p x then offset 0 (find (L.take m) x)
    else if R p x ∧ ¬ R x p then offset (m+1) (find (L.drop (m+1)) x)
    else ⟨m, 14, 6⟩
  else ⟨0, 1, 1⟩
termination_by L.length
decreasing_by all_goals simp only [List.length_take,List.length_drop,m]; omega

private theorem estimate (d : ℕ) (L : List α) (x : α) (h : L.length < 2^d) :
    (find R L x).time ≤ 14*d+1 ∧ (find R L x).space ≤ 6*d+1 := by
  induction d generalizing L with
  | zero =>
    rw [pow_zero] at h
    rw [find]
    simp only [dif_neg (show ¬ L.length / 2 < L.length by omega)]
    exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    rw [pow_succ] at h
    let m := L.length / 2
    have hl := ih (L.take m) (by simp only [List.length_take,m]; omega)
    have hr := ih (L.drop (m+1)) (by simp only [List.length_drop,m]; omega)
    rw [find]
    dsimp only [m] at hl hr
    dsimp only
    split <;> simp only [offset] <;> (try split_ifs) <;> (try dsimp only) <;> constructor <;> omega

theorem time_bound (L : List α) (x : α) :
    (find R L x).time ≤ 16 * (L.length.log2 + 1) := by
  have := (estimate R (L.length.log2+1) L x Nat.lt_log2_self).1
  omega

theorem space_bound (L : List α) (x : α) :
    (find R L x).space ≤ 16 * (L.length.log2 + 1) := by
  have := (estimate R (L.length.log2+1) L x Nat.lt_log2_self).2
  omega


variable (anti : ∀ a b, R a b → R b a → a = b)

include anti in
private theorem located (d : ℕ) {L : List α} (ord : L.Pairwise R)
    {x : α} (hx : x ∈ L) (h : L.length < 2^d) :
    (find R L x).slot < L.length ∧ L[(find R L x).slot]? = some x := by
  induction d generalizing L with
  | zero =>
    rw [pow_zero] at h
    have := List.length_pos_of_mem hx
    omega
  | succ k ih =>
    rw [pow_succ] at h
    let m := L.length / 2
    have hm : m < L.length := by
      have := List.length_pos_of_mem hx
      unfold m
      omega
    let p := L[m]
    have eq : L.take m ++ p :: L.drop (m+1) = L := by
      rw [show p :: L.drop (m+1) = L.drop m from (List.drop_eq_getElem_cons hm).symm,
        List.take_append_drop]
    have pos : x ∈ L.take m ∨ x = p ∨ x ∈ L.drop (m+1) := by
      have hz : x ∈ L.take m ++ p :: L.drop (m+1) := eq.symm ▸ hx
      simpa only [List.mem_append,List.mem_cons] using hz
    have sides : (L.take m ++ p :: L.drop (m+1)).Pairwise R := eq.symm ▸ ord
    obtain ⟨hl,hr,between⟩ := List.pairwise_append.mp sides
    obtain ⟨right,hs⟩ := List.pairwise_cons.mp hr
    have left (h' : x ∈ L.take m) : R x p := between _ h' _ (List.mem_cons_self ..)
    rw [find]
    dsimp only
    rw [dif_pos hm]
    by_cases h₁ : R x p ∧ ¬ R p x
    · rw [if_pos h₁]
      have hxl : x ∈ L.take m := by
        rcases pos with z|z|z
        · exact z
        · exact False.elim (h₁.2 (by rw [← z]; simpa only [← z] using h₁.1))
        · exact False.elim (h₁.2 (right x z))
      obtain ⟨bound,e⟩ := ih hl hxl (by simp only [List.length_take,m]; omega)
      have lo : (find R (L.take m) x).slot < m := by
        rw [List.length_take] at bound
        omega
      rw [List.getElem?_take_of_lt lo] at e
      simp only [offset,zero_add]
      exact ⟨lo.trans hm,e⟩
    rw [if_neg h₁]
    by_cases h₂ : R p x ∧ ¬ R x p
    · rw [if_pos h₂]
      have hxr : x ∈ L.drop (m+1) := by
        rcases pos with z|z|z
        · exact False.elim (h₂.2 (left z))
        · exact False.elim (h₂.2 (by rw [← z]; simpa only [← z] using h₂.1))
        · exact z
      obtain ⟨bound,e⟩ := ih hs hxr (by simp only [List.length_drop,m]; omega)
      rw [List.length_drop] at bound
      rw [List.getElem?_drop] at e
      exact ⟨show m+1 + (find R (L.drop (m+1)) x).slot < L.length by omega,e⟩
    rw [if_neg h₂]
    have xp : x = p := by
      rcases pos with z|z|z
      · exact anti _ _ (left z) (by by_contra v; exact h₁ ⟨left z,v⟩)
      · exact z
      · exact anti _ _ (by by_contra v; exact h₂ ⟨right x z,v⟩) (right x z)
    refine ⟨hm,?_⟩
    change L[m]? = some x
    rw [List.getElem?_eq_getElem hm]
    exact congrArg some xp.symm

include anti in
theorem correct {L : List α} (ord : L.Pairwise R) {x : α} (hx : x ∈ L) :
    (find R L x).slot < L.length ∧ L[(find R L x).slot]? = some x :=
  located R anti (L.length.log2+1) ord hx Nat.lt_log2_self

include anti in
theorem injective {L : List α} (ord : L.Pairwise R) :
    Set.InjOn (fun x => (find R L x).slot) {x | x ∈ L} := by
  intro x hx y hy eq
  have a := (correct R anti ord hx).2
  have b := (correct R anti ord hy).2
  change (find R L x).slot = (find R L y).slot at eq
  rw [eq] at a
  exact Option.some.inj (a.symm.trans b)

end Equilibrium.KeyIndex
