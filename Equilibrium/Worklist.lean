import Equilibrium.Base

/-!
# Multi-source worklist search on adjacency lists

A unit-cost RAM has a mark bit indexed by vertex ID and an adjacency-list
header for each vertex in D. Vertices are IDs. The mathematical value of
the mark array is a Finset. The cost model below charges a cell access for
a bit test or write. The bounds concern this RAM, without any requirement
that Lean's runtime representation of Finset implement random access.

The executable transition pops a pending ID, ignores it if already marked,
and otherwise sets the bit and pushes the outgoing row. Repeated entries
and loops are allowed. The additional counts in 'trace' are ghost fields.
The equivalence to the tail-recursive 'execute' is proved separately.
-/
namespace Equilibrium.Worklist
open Finset
variable {V : Type*} [DecidableEq V]

variable (adj : V → List V)

/-- The stack is top-first. Fuel is a guard against nontermination on
malformed inputs. On a closed domain the guard can never interrupt a run. -/
def execute : ℕ → Finset V → List V → Finset V
  | 0, m, _ => m
  | _+1, m, [] => m
  | n+1, m, u::q =>
      if u ∈ m then execute n m q
      else execute n (insert u m) (adj u ++ q)

/-- Counters for the stack-machine trace. Depth includes the initial stack.
A row is opened exactly on a first visit. The scans count adjacency entries. -/
structure Trace (V : Type*) where
  marks : Finset V
  pops : ℕ
  opened : ℕ
  scans : ℕ
  depth : ℕ

def Trace.tick (z : Trace V) (fresh entries before : ℕ) : Trace V :=
  ⟨z.marks, z.pops + 1, z.opened + fresh, z.scans + entries, max before z.depth⟩

def trace : ℕ → Finset V → List V → Trace V
  | 0, m, q => ⟨m,0,0,0,q.length⟩
  | _+1, m, [] => ⟨m,0,0,0,0⟩
  | n+1, m, u::q =>
      if u ∈ m then (trace n m q).tick 0 0 (q.length+1)
      else (trace n (insert u m) (adj u ++ q)).tick 1 (adj u).length (q.length+1)

theorem execute_eq (n : ℕ) (m : Finset V) (q : List V) :
    execute adj n m q = (trace adj n m q).marks := by
  induction n generalizing m q with
  | zero => rfl
  | succ n ih =>
    cases q with
    | nil => rfl
    | cons u q =>
      simp only [execute, trace]
      split <;> exact ih _ _

variable (roots : List V) (D : Finset V)

def Reached (v : V) : Prop :=
  ∃ r ∈ roots, Relation.ReflTransGen (fun i j => j ∈ adj i) r v

/-- All live items are reachable and in the domain. Each source and each
neighbor of a processed vertex is either processed or waiting to be popped. -/
structure Inv (m : Finset V) (q : List V) : Prop where
  live : ∀ v, v ∈ m ∨ v ∈ q → v ∈ D ∧ Reached adj roots v
  start : ∀ v ∈ roots, v ∈ m ∨ v ∈ q
  close : ∀ u ∈ m, ∀ v ∈ adj u, v ∈ m ∨ v ∈ q

variable {adj roots D}

omit [DecidableEq V] in
theorem Inv.startup (hr : ∀ v ∈ roots, v ∈ D) : Inv adj roots D ∅ roots := by
  refine ⟨?_,fun v h => Or.inr h,by simp⟩
  intro v h
  have hv : v ∈ roots := h.resolve_left (by simp)
  exact ⟨hr _ hv,v,hv,.refl⟩

variable {m : Finset V} {q : List V} {u : V}

omit [DecidableEq V] in
theorem Inv.skip (inv : Inv adj roots D m (u :: q)) (hu : u ∈ m) :
    Inv adj roots D m q := by
  have pass (v) : v ∈ m ∨ v ∈ u::q → v ∈ m ∨ v ∈ q := by
    simp only [List.mem_cons]
    rintro (h|rfl|h)
    · exact .inl h
    · exact .inl hu
    · exact .inr h
  refine ⟨fun v h => inv.live v (h.imp_right (List.mem_cons_of_mem u)),
    fun v h => pass v (inv.start v h),fun i hi v hv => pass v (inv.close i hi v hv)⟩

theorem Inv.openRow (inv : Inv adj roots D m (u :: q))
    (ha : ∀ v ∈ D, ∀ w ∈ adj v, w ∈ D) :
    Inv adj roots D (insert u m) (adj u ++ q) := by
  have pass (v) : v ∈ m ∨ v ∈ u::q → v ∈ insert u m ∨ v ∈ adj u ++ q := by
    simp only [List.mem_cons, mem_insert, List.mem_append]
    tauto
  refine ⟨?_,fun v h => pass v (inv.start v h),?_⟩
  · intro v h
    simp only [mem_insert,List.mem_append] at h
    rcases h with (rfl|h)|(h|h)
    · exact inv.live _ (.inr (List.mem_cons_self ..))
    · exact inv.live _ (.inl h)
    · obtain ⟨hu,r,hr,w⟩ := inv.live u (.inr (List.mem_cons_self ..))
      exact ⟨ha _ hu _ h,r,hr,w.tail h⟩
    · exact inv.live _ (.inr (List.mem_cons_of_mem _ h))
  · intro i hi v hv
    rcases mem_insert.mp hi with rfl|hi
    · exact .inr (List.mem_append.mpr (.inl hv))
    · exact pass v (inv.close _ hi _ hv)

omit [DecidableEq V] in
theorem Inv.finish (inv : Inv adj roots D m []) (v : V) :
    v ∈ m ↔ Reached adj roots v := by
  refine ⟨fun h => (inv.live _ (.inl h)).2,?_⟩
  rintro ⟨r,hr,w⟩
  induction w with
  | refl => exact (inv.start _ hr).resolve_right (List.not_mem_nil)
  | tail _ e ih => exact (inv.close _ ih _ e).resolve_right (List.not_mem_nil)



/-- The remaining edge budget contains the rows still unopened. In
particular, duplicates in a row or on the stack are legitimate. -/
def entries (adj : V → List V) (D : Finset V) : ℕ :=
  ∑ v ∈ D, (adj v).length

private theorem debit (inv : Inv adj roots D m (u :: q)) (hu : u ∉ m) :
    (D \ insert u m).card + 1 = (D \ m).card ∧
    entries adj (D \ insert u m) + (adj u).length = entries adj (D \ m) := by
  have hu' : u ∈ D \ m :=
    mem_sdiff.mpr ⟨(inv.live u (.inr (List.mem_cons_self ..))).1,hu⟩
  have eq : D \ insert u m = (D \ m).erase u := by
    ext v
    simp only [mem_sdiff,mem_insert,mem_erase]
    tauto
  rw [eq]
  exact ⟨card_erase_add_one hu',sum_erase_add _ (fun v => (adj v).length) hu'⟩

/-- Resource and correctness certificate for any intermediate state.
The exact pop identity also certifies that no work remains at termination. -/
structure Certificate (adj : V → List V) (roots : List V) (D m : Finset V)
    (q : List V) (z : Trace V) : Prop where
  marks : ∀ v, v ∈ z.marks ↔ Reached adj roots v
  pops : z.pops = q.length + z.scans
  opened : z.opened ≤ (D \ m).card
  scans : z.scans ≤ entries adj (D \ m)
  depth : z.depth ≤ q.length + z.scans

private theorem empty_run (inv : Inv adj roots D m []) :
    Certificate adj roots D m [] ⟨m,0,0,0,0⟩ :=
  ⟨inv.finish,by simp,Nat.zero_le _,Nat.zero_le _,le_rfl⟩

/-- The potential is stack size plus the sum of unopened row lengths.
Every pop decreases it by exactly one, even when it pushes a whole row. -/
theorem invariant (ha : ∀ v ∈ D, ∀ w ∈ adj v, w ∈ D)
    (inv : Inv adj roots D m q) {fuel : ℕ}
    (hf : q.length + entries adj (D \ m) ≤ fuel) :
    Certificate adj roots D m q (trace adj fuel m q) := by
  induction fuel generalizing m q with
  | zero =>
    cases q with
    | nil => exact empty_run inv
    | cons u q => simp at hf
  | succ n ih =>
    cases q with
    | nil => exact empty_run inv
    | cons u q =>
      rw [List.length_cons] at hf
      rw [trace]
      split
      · rename_i hu
        have h := ih (inv.skip hu) (by omega)
        obtain ⟨hm,hp,ho,hs,hd⟩ := h
        refine ⟨hm,?_,?_,?_,?_⟩ <;> simp only [Trace.tick,List.length_cons] <;> omega
      · rename_i hu
        obtain ⟨hc,he⟩ := debit inv hu
        have h := ih (inv.openRow ha) (by rw [List.length_append]; omega)
        obtain ⟨hm,hp,ho,hs,hd⟩ := h
        rw [List.length_append] at hp hd
        refine ⟨hm,?_,?_,?_,?_⟩ <;> simp only [Trace.tick,List.length_cons] <;> omega

variable (adj roots D)

def fuel : ℕ := roots.length + entries adj D

theorem certificate (hr : ∀ v ∈ roots, v ∈ D) (ha : ∀ v ∈ D, ∀ w ∈ adj v, w ∈ D) :
    Certificate adj roots D ∅ roots (trace adj (fuel adj roots D) ∅ roots) := by
  exact invariant ha (Inv.startup hr) (by simp [fuel])


structure Result (V : Type*) where
  marks : Finset V
  steps : ℕ
  peak : ℕ

/-- RAM accounting, in elementary operations and auxiliary words.

* Two fixed operations include the final empty-stack test.
* Each vertex needs a clear, a row-header read and a length accumulation.
  We additionally allow one scan of all input entries for the total length.
  Each root is read and pushed once.
* Each iteration tests, pops and reads one mark. First visits also write
  one mark and read a row header. Every scanned neighbor is read and pushed.
* Auxiliary storage comprises eight registers, one mark cell per ID, and
  the deepest stack. The read-only input is excluded.

The trace is an analysis of execute, not a second run of the traversal.
The model uses row lengths and IDs in single RAM words. -/
def search : Result V :=
  let n := fuel adj roots D
  let z := trace adj n ∅ roots
  ⟨execute adj n ∅ roots,
    2 + 3*D.card + 2*roots.length + entries adj D +
      3*z.pops + 2*z.opened + 2*z.scans,
    8 + D.card + z.depth⟩

variable (hr : ∀ v ∈ roots, v ∈ D) (ha : ∀ v ∈ D, ∀ w ∈ adj v, w ∈ D)
include hr ha

theorem correct (v : V) :
    v ∈ (search adj roots D).marks ↔
      ∃ r ∈ roots, Relation.ReflTransGen (fun i j => j ∈ adj i) r v := by
  change v ∈ execute adj (fuel adj roots D) ∅ roots ↔ _
  rw [execute_eq]
  exact (certificate adj roots D hr ha).marks v

theorem time_bound :
    (search adj roots D).steps ≤ 16 * (1 + roots.length + D.card +
      ∑ v ∈ D, (adj v).length) := by
  obtain ⟨_,hp,ho,hs,_⟩ := certificate adj roots D hr ha
  simp only [search,sdiff_empty,entries] at hp ho hs ⊢
  omega

theorem space_bound :
    (search adj roots D).peak ≤ 16 * (1 + roots.length + D.card +
      ∑ v ∈ D, (adj v).length) := by
  obtain ⟨_,_,_,hs,hd⟩ := certificate adj roots D hr ha
  simp only [search,sdiff_empty,entries] at hs hd ⊢
  omega

end Equilibrium.Worklist
