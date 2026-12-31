import Equilibrium.FiniteTest

/-!
# Sparse graph construction for §3.3

Keys are sorted by date, then from strongest to weakest. Duplicate
occurrences may stay in the array. Equal bounds name the same vertex.
Hence no preliminary deduplication pass or all-pairs local test is needed.
-/
noncomputable section
namespace Equilibrium.Fast
open scoped Classical
open Relation
variable {T : Type*}

theorem force_trans {a b c : Bound T} (h : a.forces b) (k : b.forces c) :
    a.forces c := by
  refine ⟨h.1.trans k.1, ?_⟩
  rcases h.2 with h|⟨h,u⟩ <;> rcases k.2 with k|⟨k,v⟩
  · exact .inl (k.trans h)
  · exact .inl (k.trans_lt h)
  · exact .inl (k.trans_le h.le)
  · exact .inr ⟨k.trans h, u.imp_right (fun w => v.resolve_left (by simp [w]))⟩

theorem force_eq {a b : Bound T} (h : a.forces b) (k : b.forces a) : a = b := by
  have he : b.cut = a.cut := le_antisymm (h.2.elim le_of_lt (fun e => e.1.le))
    (k.2.elim le_of_lt (fun e => e.1.le))
  have hs := (h.2.resolve_left (not_lt.mpr he.ge)).2
  have ks := (k.2.resolve_left (not_lt.mpr he.le)).2
  have hh : a.strict = b.strict := by
    cases ea : a.strict <;> cases eb : b.strict <;> simp_all
  have hd := h.1
  cases a; cases b
  simp_all

variable [LinearOrder T]
def before (a b : Bound T) : Prop := a.date < b.date ∨ a.forces b

theorem total (a b : Bound T) : before a b ∨ before b a := by
  rcases lt_trichotomy a.date b.date with h|h|h
  · exact .inl (.inl h)
  · rcases lt_trichotomy b.cut a.cut with k|k|k
    · exact .inl (.inr ⟨h,.inl k⟩)
    · cases e : a.strict
      · exact .inr (.inr ⟨h.symm,.inr ⟨k.symm,.inr e⟩⟩)
      · exact .inl (.inr ⟨h,.inr ⟨k,.inl e⟩⟩)
    · exact .inr (.inr ⟨h.symm,.inl k⟩)
  · exact .inr (.inl h)

theorem trans (a b c : Bound T) (h : before a b) (k : before b c) : before a c := by
  rcases h with h|h <;> rcases k with k|k
  · exact .inl (h.trans k)
  · exact .inl (h.trans_eq k.1)
  · exact .inl (h.1.trans_lt k)
  · exact .inr (force_trans h k)

theorem antisymm {a b : Bound T} (h : before a b) (k : before b a) : a = b := by
  rcases h with h|h <;> rcases k with k|k
  · exact (lt_asymm h k).elim
  · exact (h.ne k.1.symm).elim
  · exact (k.ne h.1.symm).elim
  · exact force_eq h k

abbrev Arc (T : Type*) := Bound T × Bound T

/-- Linear scan of adjacent records. -/
def chain : List (Bound T) → List (Arc T)
  | [] => []
  | [_] => []
  | a::b::l => if a.date = b.date then (a,b) :: chain (b::l) else chain (b::l)

theorem chain_length (l : List (Bound T)) : (chain l).length ≤ l.length := by
  induction l with
  | nil => simp [chain]
  | cons a l ih =>
    cases l with
    | nil => simp [chain]
    | cons b l => rw [chain]; split <;> simp only [List.length_cons] at * <;> omega

theorem chain_mono (a : Bound T) (l : List (Bound T)) {p : Arc T}
    (h : p ∈ chain l) : p ∈ chain (a::l) := by
  cases l with
  | nil => simp [chain] at h
  | cons b l =>
    rw [chain]
    split
    · exact List.mem_cons_of_mem _ h
    · exact h

theorem chain_sound {l : List (Bound T)} (hs : l.Pairwise before) {a b : Bound T}
    (h : (a,b) ∈ chain l) : a ∈ l ∧ b ∈ l ∧ a.forces b := by
  induction l with
  | nil => simp [chain] at h
  | cons x l ih =>
    have ⟨head,tail⟩ := List.pairwise_cons.mp hs
    have old (he : (a,b) ∈ chain l) : a ∈ x::l ∧ b ∈ x::l ∧ a.forces b := by
      obtain ⟨ha,hb,hf⟩ := ih tail he
      exact ⟨List.mem_cons_of_mem _ ha,List.mem_cons_of_mem _ hb,hf⟩
    cases l with
    | nil => simp [chain] at h
    | cons y l =>
      rw [chain] at h
      split at h
      · rename_i eq
        rcases List.mem_cons.mp h with e|e
        · cases e
          exact ⟨by simp,by simp,(head _ (by simp)).resolve_left (not_lt.mpr eq.ge)⟩
        · exact old e
      · exact old h

theorem chain_complete {l : List (Bound T)} (hs : l.Pairwise before) {a b : Bound T}
    (ha : a ∈ l) (hb : b ∈ l) (h : a.forces b) :
    ReflTransGen (fun i j => (i,j) ∈ chain l) a b := by
  induction l generalizing a with
  | nil => simp at ha
  | cons x l ih =>
    have ⟨head,tail⟩ := List.pairwise_cons.mp hs
    by_cases e : a = b
    · subst b; exact .refl
    have hbt : b ∈ l := by
      rcases List.mem_cons.mp hb with rfl|u
      · have ht := (List.mem_cons.mp ha).resolve_left e
        exact (e (antisymm (.inr h) (head _ ht))).elim
      · exact u
    rcases List.mem_cons.mp ha with rfl|ht
    · cases l with
      | nil => simp at hbt
      | cons y l =>
        have hy : before y b := by
          rcases List.mem_cons.mp hbt with u|u
          · subst y; exact (total b b).elim id id
          · exact (List.pairwise_cons.mp tail).1 _ u
        have hx := head y (by simp)
        have eq : a.date = y.date := by
          have h1 := hx.elim le_of_lt (fun e => e.1.le)
          have h2 := hy.elim le_of_lt (fun e => e.1.le)
          exact le_antisymm h1 (h2.trans h.1.ge)
        have h1 := hy.resolve_left (not_lt.mpr (eq.symm.trans h.1).ge)
        apply ReflTransGen.trans (b := y)
        · apply ReflTransGen.single
          rw [chain,if_pos eq]
          exact List.mem_cons_self
        · exact (ih tail (by simp) hbt h1).mono (fun _ _ => chain_mono _ _)
    · exact (ih tail ht hbt h).mono (fun _ _ => chain_mono _ _)

end Equilibrium.Fast
