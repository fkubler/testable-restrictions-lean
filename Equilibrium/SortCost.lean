import Equilibrium.Base

/-!
# Costed comparison sort

All records and pointers take constant space. The operation count charges
list inspections, pointer advances, comparisons, cons operations and constant
bookkeeping. Auxiliary space counts frames and live buffers in a sequential
depth-first execution. Reusing the memory of a completed call is allowed.

Each nonterminal merge advances one input. At a sort node we charge linear
scans of the input length, take and drop, even if an implementation could
share the scans. Time and space are mathematical counters, so their own
computation is outside the algorithm's cost.
-/

namespace Equilibrium.SortCost

variable {α : Type*}

structure Run (α : Type*) where
  out : List α
  time : ℕ
  space : ℕ

variable (R : α → α → Prop) [DecidableRel R]

private def push (x : α) (r : Run α) : Run α :=
  ⟨x :: r.out, r.time + 5, r.space + 2⟩

/-- Two list inspections, a comparison, a recursive call and a cons.
The space charge reserves one frame and one cons cell. -/
def merge : List α → List α → Run α
  | [], ys => ⟨ys, 2, 1⟩
  | xs, [] => ⟨xs, 2, 1⟩
  | x :: xs, y :: ys =>
    if R x y then push x (merge xs (y :: ys))
    else push y (merge (x :: xs) ys)

def cmp (a b : α) := decide (R a b)

theorem merge_spec (xs ys : List α) :
    (merge R xs ys).out = List.merge xs ys (cmp R) ∧
    (merge R xs ys).time ≤ 5 * (xs.length + ys.length) + 2 ∧
    (merge R xs ys).space ≤ 2 * (xs.length + ys.length) + 1 := by
  induction xs generalizing ys with
  | nil => simp [merge]
  | cons x xs ih =>
    induction ys with
    | nil => simp [merge]
    | cons y ys jh =>
      rw [merge, List.cons_merge_cons]
      by_cases h : R x y
      · obtain ⟨e,t,s⟩ := ih (y :: ys)
        simp only [cmp, h, ↓reduceIte, decide_true, push, e, List.length_cons] at *
        exact ⟨trivial, by omega, by omega⟩
      · obtain ⟨e,t,s⟩ := jh
        simp only [cmp, h, ↓reduceIte, decide_false, Bool.false_eq_true, push, e,
          List.length_cons] at *
        exact ⟨trivial, by omega, by omega⟩

/-- Sequential calls use the larger of the three workspaces. Reserve three
input-sized buffers plus a constant-size frame at this level. The split
charge covers length, two scans of a prefix, copies, and bookkeeping. -/
private def combine (n : ℕ) (u v : Run α) : Run α :=
  let w := merge R u.out v.out
  ⟨w.out, 6*n + 6 + u.time + v.time + w.time,
    3*n + 6 + max (max u.space v.space) w.space⟩

/-- Inspect at most the first two cells to recognize the base cases. -/
def sort (L : List α) : Run α :=
  if _h : L.length ≤ 1 then ⟨L, 2, 1⟩
  else
    let m := (L.length + 1) / 2
    combine R L.length (sort (L.take m)) (sort (L.drop m))
termination_by L.length
decreasing_by all_goals simp only [List.length_take,List.length_drop]; omega



private theorem join_bound (L : List α) (m k : ℕ) (h : 2 ≤ L.length)
    (hm : m = (L.length + 1)/2) (u v : Run α)
    (hu : u.out.Perm (L.take m) ∧ u.time ≤ (32*k + 2)*(L.take m).length + 2 ∧
        u.space ≤ 64*((L.take m).length+1))
    (hv : v.out.Perm (L.drop m) ∧ v.time ≤ (32*k + 2)*(L.drop m).length + 2 ∧
        v.space ≤ 64*((L.drop m).length+1)) :
    (combine R L.length u v).out.Perm L ∧
    (combine R L.length u v).time ≤ (32*(k+1)+2)*L.length + 2 ∧
    (combine R L.length u v).space ≤ 64*(L.length+1) := by
  obtain ⟨pu,tu,su⟩ := hu
  obtain ⟨pv,tv,sv⟩ := hv
  obtain ⟨e,tm,sm⟩ := merge_spec R u.out v.out
  have pm : (u.out ++ v.out).Perm L := by
    simpa only [List.take_append_drop] using pu.append pv
  have eq : u.out.length + v.out.length = L.length := by simpa using pm.length_eq
  rw [eq] at tm sm
  refine ⟨?_, ?_, ?_⟩
  · simp only [combine, e]
    exact (List.merge_perm_append _).trans pm
  · have times := Nat.add_le_add tu tv
    rw [add_add_add_comm, ← Nat.mul_add,← pu.length_eq,← pv.length_eq,eq] at times
    simp only [combine]
    rw [show (32*(k+1)+2)*L.length = (32*k+2)*L.length + 32*L.length by ring]
    omega
  · simp only [List.length_take,List.length_drop] at su sv
    simp only [combine]
    omega

private theorem estimate (k : ℕ) (L : List α) (h : L.length ≤ 2^k) :
    (sort R L).out.Perm L ∧
    (sort R L).time ≤ (32*k+2)*L.length + 2 ∧
    (sort R L).space ≤ 64*(L.length+1) := by
  induction k generalizing L with
  | zero =>
    rw [sort,dif_pos (show L.length ≤ 1 by simpa using h)]
    exact ⟨.refl _,by simp,by simp; omega⟩
  | succ k ih =>
    rw [sort]
    split
    · exact ⟨.refl _,by simp,by simp; omega⟩
    · rw [pow_succ] at h
      let m := (L.length + 1)/2
      have u := ih (L.take m) (by simp only [List.length_take,m]; omega)
      have v := ih (L.drop m) (by simp only [List.length_drop,m]; omega)
      exact join_bound R L m k (by omega) rfl _ _ u v

theorem perm (L : List α) : (sort R L).out.Perm L :=
  (estimate R (L.length.log2+1) L (Nat.lt_log2_self.le)).1

theorem time_bound (L : List α) :
    (sort R L).time ≤ 64 * (L.length + 1) * (L.length.log2 + 1) := by
  have h := (estimate R (L.length.log2+1) L (Nat.lt_log2_self.le)).2.1
  apply h.trans
  rw [show (32*(L.length.log2+1)+2)*L.length+2 =
    32*(L.length*L.length.log2) + 34*L.length + 2 by ring]
  rw [show 64 * (L.length + 1) * (L.length.log2 + 1) =
    64*(L.length*L.length.log2) + 64*L.length + 64*L.length.log2 + 64 by ring]
  omega

theorem space_bound (L : List α) :
    (sort R L).space ≤ 64 * (L.length+1) :=
  (estimate R (L.length.log2+1) L (Nat.lt_log2_self.le)).2.2


private theorem order (tr : ∀ a b c, R a b → R b c → R a c)
    (tot : ∀ a b, R a b ∨ R b a) (k : ℕ) (L : List α) (h : L.length ≤ 2^k) :
    (sort R L).out.Pairwise (fun a b => cmp R a b = true) := by
  have tiny (l : List α) (ht : l.length ≤ 1) :
      l.Pairwise (fun a b => cmp R a b = true) := by
    match l with
    | [] => simp
    | [_] => simp
    | _ :: _ :: _ => simp at ht
  induction k generalizing L with
  | zero =>
    have ht : L.length ≤ 1 := by simpa using h
    rw [sort,dif_pos ht]
    exact tiny _ ht
  | succ k ih =>
    rw [sort]
    split
    · exact tiny _ (by assumption)
    · rw [pow_succ] at h
      let m := (L.length + 1)/2
      have u := ih (L.take m) (by simp only [List.length_take,m]; omega)
      have v := ih (L.drop m) (by simp only [List.length_drop,m]; omega)
      simp only [combine]
      rw [(merge_spec R _ _).1]
      apply List.sorted_merge (le := cmp R) _ _ _ _ u v
      · simpa only [cmp, decide_eq_true_eq] using tr
      · simpa only [cmp, Bool.or_eq_true, decide_eq_true_eq] using tot

theorem sorted (tr : ∀ a b c, R a b → R b c → R a c)
    (tot : ∀ a b, R a b ∨ R b a) (L : List α) : (sort R L).out.Pairwise R := by
  simpa only [cmp, decide_eq_true_eq] using order R tr tot (L.length.log2+1) L
    (Nat.lt_log2_self.le)

end Equilibrium.SortCost
