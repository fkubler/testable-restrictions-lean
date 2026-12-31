import Equilibrium.Strong
import Equilibrium.ProgramCost

/-!
# Why size and locality do not imply uniform table preparation

A row that ignores all literals can carry a redundant query. Such a query
changes the lookup code but leaves the economic sample unchanged. We choose
these redundant queries by diagonalization against programs. This separates
the hypotheses for arbitrary families and makes no negative assertion about
uniformity of any of the unmodified constructions.
-/

namespace Equilibrium.Complexity.Nonuniform
noncomputable section
open scoped Classical
open Reductions

private theorem countableOp : Countable Op := by
  let decode : Option (Option Bool) → Op
    | none => .keep
    | some none => .pop
    | some (some b) => .push b
  have onto : Function.Surjective decode := by
    rintro (_|_|b)
    · exact ⟨none,rfl⟩
    · exact ⟨some none,rfl⟩
    · exact ⟨some (some b),rfl⟩
  exact onto.countable

private abbrev Steps (s e : ℕ) :=
  Fin (s+1) → (Fin (e+1) → Option Bool) → Option (Fin (s+1) × (Fin (e+1) → Op))

/-- The state and tape counts are natural numbers. With them fixed,
the transition table is a map between finite sets. -/
theorem countableMachine : Countable Machine := by
  letI : Countable Op := countableOp
  let decode : (Σ n : ℕ × ℕ, Steps n.1 n.2) → Machine :=
    fun m => ⟨m.1.1,m.1.2,m.2⟩
  have onto : Function.Surjective decode := fun m => ⟨⟨(m.states,m.extra),m.step⟩,rfl⟩
  exact onto.countable

theorem enumerate : ∃ f : ℕ → Program, Function.Surjective f := by
  letI : Countable Machine := countableMachine
  exact exists_surjective_nat Program

variable {v c : ℕ} {H S : Type} [Fintype H] [Fintype S]

/-- At a constant row, inserting the dummy address does not change any field. -/
def pad (D : Design H S v c) (b : Bool) : Design H S v c :=
  { D with query := fun i =>
      if b then some ((D.query i).getD (0,.a)) else D.query i }

def vary (d : Family H S) (flag : ℕ → Bool) : Family H S :=
  fun v c => pad (d v c) (flag v)

omit [Fintype H] [Fintype S] in
theorem same_sample (d : Family H S) (flag : ℕ → Bool) (G : Form v c) :
    ((vary d flag) v c).sample G = (d v c).sample G := rfl

theorem local_vary {d : Family H S} {a : Model} (hl : LocalFamily d a)
    (flag : ℕ → Bool) : LocalFamily (vary d flag) a := by
  intro v c i G G' h
  apply hl v c i G G'
  intro u j e
  apply h
  change (if flag v then some (((d v c).query i).getD (0,.a)) else (d v c).query i) = _
  rw [e]
  cases flag v <;> rfl

theorem faithful_vary [Nonempty S] {d : Family H S} {a : Model} (hf : Faithful d a)
    (flag : ℕ → Bool) : Faithful (vary d flag) a := hf

private theorem flat_increase {A : Type} (f g : A → Word)
    (le : ∀ i, (f i).length ≤ (g i).length) (l : List A) :
    (l.map f).flatten.length ≤ (l.map g).flatten.length ∧
    (∀ i ∈ l, (f i).length < (g i).length →
      (l.map f).flatten.length < (l.map g).flatten.length) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons,List.flatten_cons,List.length_append]
    refine ⟨Nat.add_le_add (le j) ih.1,?_⟩
    intro i hi h
    rcases List.mem_cons.mp hi with rfl|e
    · exact Nat.add_lt_add_of_lt_of_le h ih.1
    · exact Nat.add_lt_add_of_le_of_lt (le j) (ih.2 _ e h)

theorem longer (D : Design H S v c) (a : Model) (ht : ∃ t, D.query t = none) :
    (D.lookup a).code.length < ((pad D true).lookup a).code.length := by
  let cell (t : D.D) (u : Option (Idx c × Pos)) : Cell v c :=
    ⟨u,fun l => D.row a t (fun _ _ => l)⟩
  let f := fun t => (cell t (D.query t)).code
  let g := fun t => (cell t (some ((D.query t).getD (0,.a)))).code
  have cmp (t) : (f t).length ≤ (g t).length ∧
      (D.query t = none → (f t).length < (g t).length) := by
    unfold f g
    cases D.query t with
    | none =>
      simp only [cell,Cell.code,List.length_append]
      simp [Option.getD,unary,tag]
    | some u => exact ⟨le_rfl,fun e => by contradiction⟩
  obtain ⟨t,e⟩ := ht
  have h := (flat_increase f g (fun i => (cmp i).1) (dates D.D)).2
    t (by simp [dates]) ((cmp t).2 e)
  simp only [Lookup.code,Design.lookup,List.length_append,List.length_map,List.map_map]
  exact Nat.add_lt_add_left h _


/-- A program that writes exactly this family's table, with no time bound. -/
def Writes (d : Family H S) (a : Model) : Prop :=
  ∃ p : Program, ∀ {v c} (G : Form v c), ∃ t,
    Program.Trace p (satWord G) (pair (satWord G) ((d v c).lookup a).code) t

theorem writes_of_prepare {d : Family H S} {a : Model} (h : Prepare d a) : Writes d a := by
  obtain ⟨f,hf,eq⟩ := h
  obtain ⟨p,_,_,hp⟩ := hf.trace
  refine ⟨p,?_⟩
  intro v c G
  obtain ⟨t,run,_⟩ := hp (satWord G)
  rw [eq G] at run
  exact ⟨t,run⟩

/-- At variable count v+1, the redundant query is inserted exactly when
program v writes the unpadded target for a fixed one-clause input.
A program purporting to write all padded tables fails at its own index. -/
theorem diagonal (d : Family H S) (a : Model) (hc : ∀ v, ∃ t, (d v 0).query t = none) :
    ∃ flag, ¬ Writes (vary d flag) a := by
  obtain ⟨programs,onto⟩ := enumerate
  let G (v : ℕ) : Form v 0 := fun _ _ => (0,false)
  let out (v : ℕ) := pair (satWord (G v)) ((d v 0).lookup a).code
  let flag (v : ℕ) := decide (∃ s, Program.Trace (programs v) (satWord (G v)) (out v) s)
  refine ⟨flag,?_⟩
  rintro ⟨p,hp⟩
  obtain ⟨v,rfl⟩ := onto p
  obtain ⟨s,run⟩ := hp (G v)
  by_cases e : ∃ t, Program.Trace (programs v) (satWord (G v)) (out v) t
  · have bit : flag v = true := decide_eq_true e
    obtain ⟨t,base⟩ := e
    have eq := (base.unique run).1
    unfold vary out at eq
    rw [bit] at eq
    have len := congrArg List.length eq
    simp only [pair,List.length_append] at len
    have strict := longer (d v 0) a (hc v)
    omega
  · have bit : flag v = false := decide_eq_false e
    unfold vary at run
    rw [bit] at run
    exact e ⟨s,run⟩

open ThreeAgents
open ThreeAgents.Verifier (cap)
open ThreeAgents.Verifier.Replication (Goods)
open TwoGoods (Agents)

/-- The change is confined to the query field. The actual market,
including the ordering of its observations, is identical for every
formula. The polynomial bounds hold even for the modified table itself. -/
theorem counterexample (k n : ℕ) :
    ∃ d : Family (Agents k) (Goods n),
      LocalFamily d .general ∧ Faithful d .general ∧
      (∀ v c G, (d v c).sample G = (Strong.lowDesign k n v c).sample G) ∧
      (∀ v c, ProjectionBound (d v c) .general
        (v+1+7*(c+1)) ((n+1)*cap (v+1) (c+1) k)) ∧
      (∀ v c, ((d v c).lookup .general).code.length ≤
        tableLimit v c (Fintype.card (Agents k)) (Fintype.card (Goods n))
          (v+1+7*(c+1)) ((n+1)*cap (v+1) (c+1) k)) ∧
      ¬ Writes d .general ∧ ¬ Prepare d .general := by
  have hc (v : ℕ) : ∃ t, (Strong.lowDesign k n v 0).query t = none :=
    ⟨.inl (.inl 0),rfl⟩
  obtain ⟨flag,bad⟩ := diagonal _ .general hc
  refine ⟨vary (Strong.lowDesign k n) flag,local_vary (Strong.low_local k n) flag,
    faithful_vary (Strong.faithful k n) flag,fun _ _ _ => rfl,
    fun v c => Strong.projection4Low v c k n,?_,bad,fun h => bad (writes_of_prepare h)⟩
  intro v c
  apply table_length
  · simpa only [vary,pad,Strong.lowDesign,Idx,Fintype.card_fin] using
      (ThreeAgents.Verifier.sizes (Idx v) (Idx c) (Fin k)).2.1.le
  · intro G
    simpa only [vary,pad,Strong.lowDesign,Idx,Fintype.card_fin] using
      PairPrices.replicated_widths (ThreeAgents.Verifier.fromSAT G) (Fin k) n

end
end Equilibrium.Complexity.Nonuniform
