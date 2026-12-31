import Equilibrium.MonoPT
import Equilibrium.UniformK
import Equilibrium.UniformCompiler

/-! The sector and row exponents of the three-good construction. -/
namespace Equilibrium.Complexity.UniformK
noncomputable section
open Reductions K MatrixOrder
variable {X Y : Type} {x : X → Word} {y : Y → Word} {v c : X → ℕ}

theorem atomPT {a : ∀ i, Atom (v i) (c i)} (h : Mono.At x a) :
    PN x (fun i => atom (a i)) := by
  cases h with
  | none => exact numPT x 0
  | left _ ha => exact ((numPT x 2).mul ha).add (numPT x 1)
  | right _ ha => exact ((numPT x 2).mul ha).add (numPT x 2)

theorem varPT {a : ∀ i, Var (v i) (c i)} (h : Mono.Var x a) :
    PN x (fun i => vr (a i)) := by
  cases h with
  | mk _ ha b => exact ((numPT x 2).mul (atomPT ha)).add (numPT x (if b then 1 else 0))

theorem clPT {a : ∀ i, Clause (v i) (c i)} (h : Mono.Cl x a) :
    PN x (fun i => cr (a i)) := by
  cases h with
  | mk _ ha b => exact ((numPT x 4).mul ha).add (numPT x (if b then 2 else 0))
  | extra _ ha => exact ((numPT x 2).mul (atomPT ha)).add (numPT x 1)

inductive OK (x : X → Word) {v c : X → ℕ} : ((i : X) → Day (v i) (c i)) → Prop
  | anchor (a : ∀ i, Var (v i) (c i)) (h : Mono.Var x a) (p : Pair) :
      OK x (fun i => Node.anchor (a i) p)
  | aux (a : ∀ i, Var (v i) (c i)) (h : Mono.Var x a) (p : Aux) :
      OK x (fun i => Node.aux (a i) p)
  | mate (a : ∀ i, Var (v i) (c i)) (h : Mono.Var x a) (p : Aux) :
      OK x (fun i => Node.mate (a i) p)
  | bridge (a : ∀ i, Var (v i) (c i)) (h : Mono.Var x a) (p : Bridge) :
      OK x (fun i => Node.bridge (a i) p)
  | occ (a : ∀ i, Clause (v i) (c i)) (h : Mono.Cl x a) (p : Pos) :
      OK x (fun i => Node.occ (a i) p)
  | partner (a : ∀ i, Clause (v i) (c i)) (h : Mono.Cl x a) (p : Pos) :
      OK x (fun i => Node.partner (a i) p)

variable {t : ∀ i, Day (v i) (c i)} {l : ∀ i, Idx (v i)}

theorem OK.down (h : OK x t) (u : Y → X) (hu : PT y (fun i => x (u i))) :
    OK y (fun i => t (u i)) := by
  cases h <;> rename_i a ha p <;> constructor <;> exact ha.down u hu

theorem OK.address (h : OK x t) : PT x (fun i => Mono.addr (More.Encoded.query (t i))) := by
  cases h with
  | occ _ h p | partner _ h p => exact h.query p
  | _ => exact PT.const x [false]

theorem OK.sectorPT (h : OK x t) (hl : Index x l) (b : Bool) (j : Pos) :
    PN x (fun i => number (sector (Reduction.mono (fun _ _ => (l i,b))) (t i) j)) := by
  cases h <;> rename_i a ha p
  all_goals
    first | have e := varPT ha | have e := clPT ha; have m := varPT (ha.literal hl b p)
    cases j <;> simp only [sector,number] <;>
      repeat' first | assumption | apply PN.add | apply PN.mul | apply numPT

theorem OK.placeEq (h : OK x t) (i j : X) (p : Pos) :
    place (t i) p = place (t j) p := by
  cases h <;> rfl

theorem OK.rowEq (h : OK x t) (i j : X) : row (t i) = row (t j) := by
  cases h <;> rfl

theorem OK.fixed {f : X → ℚ} (e : ∀ i j, f i = f j) : RQ x f := by
  by_cases a : Nonempty X
  · obtain ⟨i⟩ := a
    exact (RQ.const x (f i)).change (e i)
  · exact (RQ.const x 0).change (fun i => (a ⟨i⟩).elim)

end
end Equilibrium.Complexity.UniformK
