import Equilibrium.Membership
import Equilibrium.Reductions

/-!
# Signed 3-SAT and one-literal tables

A design fixes the query of each output date before the input literals
are known. Its table is synthesized by evaluating the rational reduction
on constant formulas. The construction theorem proves the identity of
the binary output with the economy on the actual, possibly nonconstant,
formula. Uniform table generation is a separate machine hypothesis.
-/
namespace Equilibrium.Complexity
noncomputable section
open Reductions Fintype
open scoped Classical

abbrev Idx (n : ℕ) := Fin (n+1)
abbrev Lit (v : ℕ) := Idx v × Bool
abbrev Form (v c : ℕ) := Idx c → Pos → Lit v
structure Instance where
  v : ℕ
  c : ℕ
  G : Form v c

variable {v c : ℕ}
def literalWord (l : Lit v) := l.2 :: unary l.1.val
def satWord (G : Form v c) :=
  unary v ++ unary c ++ (List.ofFn fun i =>
    literalWord (G i .a) ++ literalWord (G i .b) ++ literalWord (G i .c)).flatten

def sat : Language Instance :=
  ⟨fun x => satWord x.G, fun x => Selection.ThreeSAT x.G⟩

structure Cell (v c : ℕ) where
  address : Option (Idx c × Pos)
  out : Lit v → Word

def Cell.read (a : Cell v c) (G : Form v c) :=
  a.out (a.address.elim (0,false) fun ij => G ij.1 ij.2)

def tag : Pos → ℕ
  | .a => 0
  | .b => 1
  | .c => 2

def delimit (w : Word) := unary w.length ++ w
def Cell.code (a : Cell v c) : Word :=
  let addr := a.address.elim [false] fun ij => true :: (unary ij.1.val ++ unary (tag ij.2))
  addr ++ (List.ofFn fun i : Idx v =>
    delimit (a.out (i,false)) ++ delimit (a.out (i,true))).flatten

structure Lookup (v c : ℕ) where
  pre : Word
  cells : List (Cell v c)

def Lookup.apply (L : Lookup v c) (G : Form v c) :=
  L.pre ++ (L.cells.map (fun a => a.read G)).flatten

def Lookup.code (L : Lookup v c) :=
  delimit L.pre ++ unary L.cells.length ++ (L.cells.map Cell.code).flatten

/-- This premise is independent of every economic definition. -/
def TableReader :=
  ∃ g, Poly g ∧ ∀ {v c} (L : Lookup v c) (G : Form v c),
    g (pair (satWord G) L.code) = L.apply G

variable {H S : Type} [Fintype H] [Fintype S] {a : Model}

def dates (D : Type) [Fintype D] := (Finset.univ : Finset D).toList

/-- D is a fixed set of dates. T G permits a different subtype for each
formula, with an explicit reindexing from D. -/
structure Design (H S : Type) (v c : ℕ) where
  D : Type
  [fd : Fintype D]
  query : D → Option (Idx c × Pos)
  T : Form v c → Type
  [ft : ∀ G, Fintype (T G)]
  [nt : ∀ G, Nonempty (T G)]
  idx : ∀ G, D ≃ T G
  p : ∀ G, T G → S → ℚ
  w : ∀ G, T G → S → ℚ
  m : ∀ G, H → T G → ℚ
  hp : ∀ G t i, 0 < p G t i
attribute [instance] Design.fd
instance (d : Design H S v c) (G) : Fintype (d.T G) := d.ft G
instance (d : Design H S v c) (G) : Nonempty (d.T G) := d.nt G

namespace Design
variable (d : Design H S v c)

def sample (G : Form v c) : Sample H S where
  T := d.T G
  order := (dates d.D).map (d.idx G)
  covers := by
    intro t
    obtain ⟨r,rfl⟩ := (d.idx G).surjective t
    exact List.mem_map.mpr ⟨r,by simp [dates],rfl⟩
  count := by simpa [dates] using card_congr (d.idx G)
  p := d.p G
  w := d.w G
  m := d.m G
  hp := d.hp G

def row (a : Model) (t : d.D) (G : Form v c) :=
  (d.sample G).row a (d.idx G t)

def Local (a : Model) :=
  ∀ t G G', (∀ i j, d.query t = some (i,j) → G i j = G' i j) →
    d.row a t G = d.row a t G'

def lookup (a : Model) : Lookup v c where
  pre := header (card H) (card S) (card d.D)
  cells := (dates d.D).map (fun t => ⟨d.query t,fun l => d.row a t (fun _ _ => l)⟩)

theorem read (h : d.Local a) (G : Form v c) :
    (d.lookup a).apply G = Sample.code a (d.sample G) := by
  have hc : card (d.sample G).T = card d.D := (card_congr (d.idx G)).symm
  unfold Lookup.apply Sample.code
  rw [hc]
  congr 1
  apply congrArg List.flatten
  change (List.map _ (List.map _ (dates d.D))) = List.map _ (List.map (d.idx G) (dates d.D))
  rw [List.map_map,List.map_map]
  apply congrArg (fun f => List.map f (dates d.D))
  funext t
  exact h t (fun _ _ => (d.query t).elim (0,false) (fun ij => G ij.1 ij.2)) G
    (by intro i j e; simp [e])

theorem lookup_size (a : Model) :
    (d.lookup a).cells.length = card d.D ∧ card (Lit v) = 2*(v+1) := by
  simp [lookup,dates,Lit,Idx,card_prod,Nat.mul_comm]

end Design


abbrev Family (H S : Type) := ∀ v c, Design H S v c
variable (d : Family H S) (a : Model)

/-- Only a dimension-dependent table needs to be written next to a copy
of the input. This is the machine-level uniformity obligation. -/
def Prepare :=
  ∃ f, Poly f ∧ ∀ {v c} (G : Form v c),
    f (satWord G) = pair (satWord G) ((d v c).lookup a).code

def LocalFamily := ∀ v c, (d v c).Local a

variable [Nonempty S]

def Faithful :=
  ∀ v c (G : Form v c), Selection.ThreeSAT G ↔ yes ((d v c).sample G) a

theorem karp (hl : LocalFamily d a) (hc : Faithful d a)
    (read : TableReader) (build : Prepare d a) : Reduces sat (market H S a) := by
  obtain ⟨f,hf,ef⟩ := build
  obtain ⟨g,hg,eg⟩ := read
  refine ⟨fun x => (d x.v x.c).sample x.G,⟨g ∘ f,.seq hf hg,?_⟩,fun x => hc _ _ x.G⟩
  intro x
  change g (f (satWord x.G)) = Sample.code a ((d x.v x.c).sample x.G)
  rw [ef,eg,Design.read _ (hl _ _)]

/-- Standard external complexity results and the two serialization steps
are kept explicit in each application. -/
theorem classify (hl : LocalFamily d a) (hc : Faithful d a)
    (satHard : Hard sat) (lp : PolynomialLP) (read : TableReader)
    (build : Prepare d a) (write : Compiler H S a) : Complete (market H S a) :=
  complete_of satHard (karp d a hl hc read build) (inNP a lp write)

end
end Equilibrium.Complexity
