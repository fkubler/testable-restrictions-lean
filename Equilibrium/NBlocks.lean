import Equilibrium.MonoPT
import Equilibrium.UniformNCore
import Equilibrium.UniformCompiler

/-!
# Appendix N. Generating unary group indices

The layout separates the main dates from the fixed number of additional
dates. Only main dates need a group exponent. An occurrence or partner
looks up one literal of the signed instance, while anchors need no query.
-/
namespace Equilibrium.Complexity.UniformN
noncomputable section
open MatrixOrder Reductions Reduction N Fintype
open Equilibrium.Reductions.N.Large.Q.HiddenLocal (query)

variable {X Y : Type} {x : X → Word} {y : Y → Word} {v c : X → ℕ} {k : ℕ}

theorem atomPT (hv : PN x v) {a : ∀ i, At (v i) (c i)} (h : Mono.At x a) :
    PN x (fun i => atomNum (a i)) := by
  cases h with
  | none => exact numPT x 0
  | left _ hj => exact (numPT x 1).add hj
  | right _ hj => exact ((numPT x 1).add (hv.add (numPT x 1))).add hj

theorem copyPT (hv : PN x v) {a : ∀ i, Cp (v i) (c i)} (h : Mono.Var x a) :
    PN x (fun i => copyNum (a i)) := by
  cases h with
  | mk _ hj s => exact ((atomPT hv hj).mul (numPT x 2)).add (numPT x s.toNat)

theorem rowPT (hv : PN x v) (hc : PN x c) {r : ∀ i, Rw (v i) (c i)} (h : Mono.Cl x r) :
    PN x (fun i => rowNum (r i)) := by
  cases h with
  | mk a hj s =>
    have hi : PN x (fun i => (a i).val) := hj
    exact (hi.mul (numPT x 2)).add (numPT x s.toNat)
  | extra _ hj => exact ((hc.add (numPT x 1)).mul (numPT x 2)).add (atomPT hv hj)

theorem groupCount (hv : PN x v) (hc : PN x c) :
    PN x (fun i => card (Gr (v i) (c i))) := by
  simp only [group_card]
  exact ((Mono.varCount hv hc).mul (numPT x 3)).add ((Mono.rowCount hv hc).mul (numPT x 3))

theorem dayCount (hv : PN x v) (hc : PN x c) (k : ℕ) :
    PN x (fun i => card (Day (v i) (c i) k)) := by
  simp only [day_card]
  exact ((Mono.varCount hv hc).add
    (((Mono.rowCount hv hc).mul (numPT x 3)).mul (numPT x 2))).add (numPT x k)

abbrev Main (v c : ℕ) := Node (Cp v c) (Rw v c)

inductive Block (x : X → Word) {v c : X → ℕ} : ((i : X) → Main (v i) (c i)) → Prop
  | anchor (a : ∀ i, Cp (v i) (c i)) (h : Mono.Var x a) :
      Block x (fun i => .anchor (a i))
  | occ (r : ∀ i, Rw (v i) (c i)) (h : Mono.Cl x r) (j : Pos) :
      Block x (fun i => .occ (r i) j)
  | partner (r : ∀ i, Rw (v i) (c i)) (h : Mono.Cl x r) (j : Pos) :
      Block x (fun i => .partner (r i) j)

inductive OK (x : X → Word) {v c : X → ℕ} {k : ℕ} : ((i : X) → Day (v i) (c i) k) → Prop
  | main (t : ∀ i, Main (v i) (c i)) (h : Block x t) :
      OK x (k:=k) (fun i => .inl (t i))
  | extra (d : Fin k) : OK x (v:=v) (c:=c) (fun _ => .inr d)

variable {t : ∀ i, Main (v i) (c i)} {d : ∀ i, Day (v i) (c i) k}
    {l : ∀ i, Idx (v i)}

theorem Block.down (h : Block x t) (u : Y → X) (hu : PT y (fun i => x (u i))) :
    Block y (fun i => t (u i)) := by
  cases h with
  | anchor _ h => exact .anchor _ (h.down u hu)
  | occ _ h j => exact .occ _ (h.down u hu) j
  | partner _ h j => exact .partner _ (h.down u hu) j

theorem OK.down (h : OK x d) (u : Y → X) (hu : PT y (fun i => x (u i))) :
    OK y (fun i => d (u i)) := by
  cases h with
  | main _ h => exact .main _ (h.down u hu)
  | extra d => exact .extra d

theorem OK.address (h : OK x d) : PT x (fun i => Mono.addr (query (d i))) := by
  cases h with
  | main _ h =>
    cases h with
    | anchor => exact PT.const x [false]
    | occ _ h j | partner _ h j => exact h.query j
  | extra => exact PT.const x [false]

theorem Block.numberPT (h : Block x t) (hv : PN x v) (hc : PN x c) (hl : Index x l)
    (s : Bool) (p : Pos) :
    PN x (fun i => number (group (mono (fun _ _ => (l i,s))) (t i) p)) := by
  have n := Mono.varCount hv hc
  have u := (numPT x 2).mul n
  have w := (numPT x 3).mul n
  cases h with
  | anchor _ ha =>
    have z := copyPT hv ha
    cases p
    · exact n.add z
    · exact u.add z
    · exact z
  | occ _ hr j =>
    have z := copyPT hv (hr.literal hl s j)
    have m := w.add ((numPT x 3).mul (rowPT hv hc hr))
    cases p
    · exact m.add (numPT x (tag j))
    · exact u.add z
    · exact m.add (numPT x (tag j.next))
  | partner _ hr j =>
    have z := copyPT hv (hr.literal hl s j)
    have m := w.add ((numPT x 3).mul (rowPT hv hc hr))
    cases p
    · exact u.add z
    · exact n.add z
    · exact m.add (numPT x (tag j))

theorem Block.scalePT (h : Block x t) (hv : PN x v) (hc : PN x c) (hl : Index x l)
    (s : Bool) (p : Pos) :
    RQ x (fun i => 200^number (group (mono (fun _ _ => (l i,s))) (t i) p)) := by
  simpa only [Nat.cast_ofNat] using RQ.power (h.numberPT hv hc hl s p) 200 arithmetic

theorem blockPT (hv : PN x v) (hc : PN x c) :
    RQ x (fun i => Large.Q.block (Cp (v i) (c i)) (Rw (v i) (c i))) := by
  have m := ((numPT x 4).mul (groupCount hv hc)).add (numPT x 1)
  simpa only [Nat.cast_ofNat] using RQ.power m 200 arithmetic

theorem tinyPT (hv : PN x v) (hc : PN x c) (k : ℕ) :
    RQ x (fun i => Large.Q.tiny (Cp (v i) (c i)) (Rw (v i) (c i)) k) :=
  (RQ.const x 1).div ((RQ.const x ((k : ℚ)+1)).mul (blockPT hv hc) arithmetic) arithmetic

end
end Equilibrium.Complexity.UniformN

