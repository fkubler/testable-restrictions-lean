import Equilibrium.Enumerate
import Equilibrium.GeneralEntry

namespace Equilibrium.Complexity.MatrixOrder
open Certificates GeneralEntry

variable {X Y : Type}
abbrev Rows (h t s : ℕ) := RowIndex (Fin h) (Fin t) (Fin s)
abbrev Cols (h t s : ℕ) := Fields.Col (Fin h) (Fin t) (Fin s)

inductive RowOK (x : X → Word) (h t s : X → ℕ) : (∀ i, Rows (h i) (t i) (s i)) → Prop
  | start : RowOK x h t s (fun _ => none)
  | qty {a : ∀ i, Fin (h i)} {u : ∀ i, Fin (t i)} {j : ∀ i, Fin (s i)}
      (ha : Index x a) (hu : Index x u) (hj : Index x j) (b : Bool) :
      RowOK x h t s (fun i => some (.inl (.inl (a i,u i,j i)),b))
  | supply {u : ∀ i, Fin (t i)} {j : ∀ i, Fin (s i)}
      (hu : Index x u) (hj : Index x j) (b : Bool) :
      RowOK x h t s (fun i => some (.inl (.inr (.inl (u i,j i))),b))
  | money {a : ∀ i, Fin (h i)} {u : ∀ i, Fin (t i)}
      (ha : Index x a) (hu : Index x u) (b : Bool) :
      RowOK x h t s (fun i => some (.inl (.inr (.inr (a i,u i))),b))
  | cmp {a : ∀ i, Fin (h i)} {u v : ∀ i, Fin (t i)}
      (ha : Index x a) (hu : Index x u) (hv : Index x v) (k b : Bool) :
      RowOK x h t s (fun i => some (.inr (a i,u i,v i,k),b))


inductive ColOK (x : X → Word) (h t s : X → ℕ) : (∀ i, Cols (h i) (t i) (s i)) → Prop
  | rhs : ColOK x h t s (fun _ => none)
  | scale : ColOK x h t s (fun _ => some none)
  | qty {a : ∀ i, Fin (h i)} {u : ∀ i, Fin (t i)} {j : ∀ i, Fin (s i)}
      (ha : Index x a) (hu : Index x u) (hj : Index x j) :
      ColOK x h t s (fun i => some (some (.inl (a i,u i,j i))))
  | rank {a : ∀ i, Fin (h i)} {u : ∀ i, Fin (t i)} (ha : Index x a) (hu : Index x u) :
      ColOK x h t s (fun i => some (some (.inr (a i,u i))))

variable {x : X → Word} {h t s : X → ℕ}
theorem RowOK.down {r : ∀ i, Rows (h i) (t i) (s i)} (hr : RowOK x h t s r)
    {y : Y → Word} (u : Y → X) (hu : PT y (fun i => x (u i))) :
    RowOK y (h ∘ u) (t ∘ u) (s ∘ u) (fun i => r (u i)) := by
  cases hr with
  | start => exact .start
  | qty a b c k => exact .qty (a.down u hu) (b.down u hu) (c.down u hu) k
  | supply a b k => exact .supply (a.down u hu) (b.down u hu) k
  | money a b k => exact .money (a.down u hu) (b.down u hu) k
  | cmp a b c k l => exact .cmp (a.down u hu) (b.down u hu) (c.down u hu) k l
end Equilibrium.Complexity.MatrixOrder
