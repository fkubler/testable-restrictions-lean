import Equilibrium.Stack
import Equilibrium.Design

/-! A six-tape binary stack parser. On valid inputs each displayed macro
has an explicit trace in the structured machine language. -/
namespace Equilibrium.Complexity.Reader
open Stack Reductions

inductive R where
  | src | out | formTape | back | count | len
  deriving DecidableEq
open R
instance : Fintype R := ⟨{src,out,formTape,back,count,len},by intro i; cases i <;> simp⟩
abbrev C := Cmd R
abbrev B := Bank R
abbrev P := Heads R → Bool
abbrev Feed (α : Type) := R → α

def slots {α : Type} (x y z u d w : α) : Feed α
  | src => x
  | out => y
  | formTape => z
  | back => u
  | count => d
  | len => w

abbrev s := @slots Word
abbrev op := @slots Op
infixr:60 " ;; " => Cmd.seq

def Cost (c : C) (x y : B) (k : ℕ) := ∃ n, Runs c x y n ∧ n ≤ k

namespace Cost
variable {x y z : B} {a b : C} {p : P} {k l m : ℕ}

theorem le (h : Cost a x y k) (e : k ≤ m) : Cost a x y m := by
  obtain ⟨n,hn,he⟩ := h
  exact ⟨n,hn,he.trans e⟩

theorem seq (h : Cost a x y k) (g : Cost b y z l) : Cost (a ;; b) x z (k+l) := by
  obtain ⟨n,hn,he⟩ := h
  obtain ⟨m,hm,hf⟩ := g
  exact ⟨_,.seq hn hm,Nat.add_le_add he hf⟩

theorem step (f : Heads R → R → Op) (e : act f x = y) : Cost (.step f) x y 1 :=
  ⟨_,e ▸ Runs.step f x,le_rfl⟩

theorem yes (e : p (tops x) = true) (h : Cost a x y k) : Cost (.branch p a b) x y (1+k) := by
  obtain ⟨n,hn,he⟩ := h
  exact ⟨_,.yes e hn,Nat.add_le_add_left he _⟩

theorem no (e : p (tops x) = false) (h : Cost b x y k) : Cost (.branch p a b) x y (1+k) := by
  obtain ⟨n,hn,he⟩ := h
  exact ⟨_,.no e hn,Nat.add_le_add_left he _⟩

theorem stop (e : p (tops x) = false) : Cost (.loop p a) x x 1 :=
  ⟨_,.stop e,le_rfl⟩

theorem more (e : p (tops x) = true) (h : Cost a x y k) (g : Cost (.loop p a) y z l) :
    Cost (.loop p a) x z (1+k+l) := by
  obtain ⟨n,hn,he⟩ := h
  obtain ⟨m,hm,hf⟩ := g
  exact ⟨_,.more e hn hm,Nat.add_le_add (Nat.add_le_add_left he _) hf⟩
end Cost

def ones (n : ℕ) := List.replicate n true
theorem unarySucc (n : ℕ) : unary (n+1) = true :: unary n := by
  simp [unary,List.replicate_succ]

def bit (r : R) (h : Heads R) := (h r).getD false
def live (r : R) (h : Heads R) := (h r).isSome
def pop : C := .step fun _ => op .pop .keep .keep .keep .keep .keep
def cnt : C := .step fun _ => op .keep .keep .keep .keep .pop .keep
def fwd : C := .step fun h => op .keep .keep .pop (.push (bit formTape h)) .keep .keep
def pull (keep : Bool) : C := .step fun h =>
  op .pop (if keep then .push (bit src h) else .keep) .keep .keep .keep .pop

variable (x y z u d w : Word)

theorem pop_ok (a : Bool) : Cost pop (s (a::x) y z u d w) (s x y z u d w) 1 := by
  apply Cost.step
  funext i; cases i <;> rfl

theorem cnt_ok (a : Bool) : Cost cnt (s x y z u (a::d) w) (s x y z u d w) 1 := by
  apply Cost.step
  funext i; cases i <;> rfl

theorem fwd_ok (a : Bool) : Cost fwd (s x y (a::z) u d w) (s x y z (a::u) d w) 1 := by
  apply Cost.step
  funext i; cases i <;> rfl

def build (save : Bool) : C :=
  .loop (bit src) (.step (fun _ => op .pop .keep .keep .keep .keep
    (if save then .push true else .keep))) ;; pop

theorem build_ok (n : ℕ) (save : Bool) :
    Cost (build save) (s (unary n ++ x) y z u d w)
      (s x y z u d (if save then ones n ++ w else w)) (2*n+2) := by
  have main (w : Word) (n : ℕ) :
      Cost (.loop (bit src) (.step (fun _ => op .pop .keep .keep .keep .keep
        (if save then .push true else .keep)))) (s (unary n ++ x) y z u d w)
        (s (false::x) y z u d (if save then ones n ++ w else w)) (2*n+1) := by
    induction n generalizing w with
    | zero =>
      cases save <;> exact Cost.stop rfl
    | succ n ih =>
      rw [unarySucc,List.cons_append]
      have r := ih (if save then true::w else w)
      have e : (if save then ones n ++ (if save then true::w else w) else
          if save then true::w else w) = (if save then ones (n+1) ++ w else w) := by
        cases save <;> simp [ones,List.replicate_add,List.append_assoc]
      rw [e] at r
      refine (Cost.more (by rfl) (k := 1) ?_ r).le (by omega)
      apply Cost.step
      funext i; cases i <;> cases save <;> rfl
  exact (main w n).seq (pop_ok _ _ _ _ _ _ _)

end Equilibrium.Complexity.Reader
