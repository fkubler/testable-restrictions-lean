import Equilibrium.Complexity

/-! A structured language for the binary stack machine. -/
namespace Equilibrium.Complexity.Stack
abbrev Bank (I : Type) := I → Word
abbrev Heads (I : Type) := I → Option Bool
variable {I : Type}
def tops (s : Bank I) : Heads I := fun i => (s i).head?
def init [DecidableEq I] (i : I) (w : Word) : Bank I := fun j => if j = i then w else []
inductive Cmd (I : Type)
  | step (f : Heads I → I → Op)
  | seq (a b : Cmd I)
  | branch (p : Heads I → Bool) (a b : Cmd I)
  | loop (p : Heads I → Bool) (a : Cmd I)

def act (f : Heads I → I → Op) (s : Bank I) : Bank I :=
  fun i => (f (tops s) i).act (s i)

inductive Runs : Cmd I → Bank I → Bank I → ℕ → Prop
  | step (f : Heads I → I → Op) (s : Bank I) : Runs (.step f) s (act f s) 1
  | seq {a b : Cmd I} {s t u : Bank I} {n m : ℕ} :
      Runs a s t n → Runs b t u m → Runs (.seq a b) s u (n+m)
  | yes {p : Heads I → Bool} {a b : Cmd I} {s t : Bank I} {n : ℕ} :
      p (tops s) = true → Runs a s t n → Runs (.branch p a b) s t (1+n)
  | no {p : Heads I → Bool} {a b : Cmd I} {s t : Bank I} {n : ℕ} :
      p (tops s) = false → Runs b s t n → Runs (.branch p a b) s t (1+n)
  | stop {p : Heads I → Bool} {a : Cmd I} {s : Bank I} :
      p (tops s) = false → Runs (.loop p a) s s 1
  | more {p : Heads I → Bool} {a : Cmd I} {s t u : Bank I} {n m : ℕ} :
      p (tops s) = true → Runs a s t n → Runs (.loop p a) t u m →
      Runs (.loop p a) s u (1+n+m)
end Equilibrium.Complexity.Stack
