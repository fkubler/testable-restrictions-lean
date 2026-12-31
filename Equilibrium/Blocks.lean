import Equilibrium.IntegralPT
import Equilibrium.UniformOrder

/-! Generating the four blocks of dates without advice. A block fixes
the constructor and, where relevant, the position within the clause. -/
namespace Equilibrium.Complexity.Uniform
open MatrixOrder ThreeAgents
noncomputable section

abbrev Day (v c : ℕ) := Date (Idx v) (Idx c)
abbrev Sign (v c : ℕ) := ThreeAgents.Lit (Idx v) (Idx c)
variable {X Y : Type} {x : X → Word} {y : Y → Word} {v c : X → ℕ}
inductive Block (x : X → Word) {v c : X → ℕ} : ((i : X) → Day (v i) (c i)) → Prop
  | variableDay (a : (i : X) → Idx (v i)) (h : Index x a) :
      Block x (v:=v) (c:=c) (fun i => .inl (.inl (a i)))
  | auxiliary (a : (i : X) → Idx (c i)) (h : Index x a) (j : Person) :
      Block x (v:=v) (c:=c) (fun i => .inl (.inr (a i,j)))
  | clause (a : (i : X) → Idx (c i)) (h : Index x a) :
      Block x (v:=v) (c:=c) (fun i => .inr (.inl (a i)))
  | link (a : (i : X) → Idx (c i)) (h : Index x a) (j : Person) :
      Block x (v:=v) (c:=c) (fun i => .inr (.inr (a i,j)))

variable {t : (i : X) → Day (v i) (c i)}

theorem Block.down (ht : Block x t) (u : Y → X) (hu : PT y (fun i => x (u i))) :
    Block y (fun i => t (u i)) := by
  cases ht with
  | variableDay _ h => exact .variableDay _ (h.down u hu)
  | auxiliary _ h j => exact .auxiliary _ (h.down u hu) j
  | clause _ h => exact .clause _ (h.down u hu)
  | link _ h j => exact .link _ (h.down u hu) j

theorem Block.addr (ht : Block x t) :
    PT x (fun i => (Verifier.query (t i)).elim [false] fun ij =>
      true :: (unary ij.1.val ++ unary (tag ij.2))) := by
  cases ht with
  | variableDay | clause => exact PT.const x [false]
  | auxiliary a h j | link a h j =>
    exact (PT.const x [true]).append
      (PT.append (f:=fun i => unary (a i).val) h (numPT x (tag (Verifier.position j))))
