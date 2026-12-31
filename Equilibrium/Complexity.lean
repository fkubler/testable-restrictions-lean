import Equilibrium.CertificateSize

/-!
# Polynomial time and NP over binary words

A program is a finite-control machine on finitely many binary tapes, or a
finite sequential composition of such machines. Polynomial bounds apply on
all binary strings, including malformed ones. The decision problems below
use valid encodings. A many-one map must produce a valid target encoding.
-/
namespace Equilibrium.Complexity

abbrev Word := List Bool

inductive Op where
  | keep | pop | push (bit : Bool)

def Op.act (w : Word) : Op → Word
  | .keep => w
  | .pop => w.tail
  | .push b => b :: w

structure Machine where
  states : ℕ
  extra : ℕ
  step : Fin (states + 1) → (Fin (extra + 1) → Option Bool) →
    Option (Fin (states + 1) × (Fin (extra + 1) → Op))

namespace Machine
def run (M : Machine) : ℕ → Fin (M.states + 1) → (Fin (M.extra + 1) → Word) → Option Word
  | 0, _, _ => none
  | k+1, q, tapes =>
    match M.step q (fun i => (tapes i).head?) with
    | none => some (tapes 0)
    | some (r, a) => run M k r (fun i => (a i).act (tapes i))

def eval (M : Machine) (k : ℕ) (w : Word) :=
  M.run k 0 (fun i => if i = 0 then w else [])
end Machine

def budget (c k n : ℕ) := c * (n + 1)^k

inductive Poly : (Word → Word) → Prop
  | machine {f : Word → Word} (M : Machine) (c k : ℕ)
      (proof : ∀ w, M.eval (budget c k w.length) w = some (f w)) : Poly f
  | seq {f g} : Poly f → Poly g → Poly (g ∘ f)

def unary (n : ℕ) : Word := List.replicate n true ++ [false]
def pair (x y : Word) := unary x.length ++ x ++ y

universe u v w
structure Language (X : Type u) where
  code : X → Word
  yes : X → Prop

variable {X : Type u} {Y : Type v} {Z : Type w}

def InNP (P : Language X) : Prop :=
  ∃ (c k : ℕ) (f : Word → Word), Poly f ∧ ∀ x, P.yes x ↔
    ∃ z : Word, z.length ≤ budget c k (P.code x).length ∧ f (pair (P.code x) z) = [true]

def Computes (p : X → Word) (q : Y → Word) (r : X → Y) : Prop :=
  ∃ f, Poly f ∧ ∀ x, f (p x) = q (r x)

def Reduces (P : Language X) (Q : Language Y) : Prop :=
  ∃ r : X → Y, Computes P.code Q.code r ∧ ∀ x, P.yes x ↔ Q.yes (r x)

def Hard (P : Language X) : Prop :=
  ∀ L : Word → Prop, InNP ⟨id,L⟩ → Reduces ⟨id,L⟩ P

def Complete (P : Language X) := InNP P ∧ Hard P

theorem Reduces.trans {P : Language X} {Q : Language Y} {R : Language Z}
    (h : Reduces P Q) (g : Reduces Q R) : Reduces P R := by
  obtain ⟨i,⟨f,hf,ef⟩,hi⟩ := h
  obtain ⟨j,⟨l,hl,el⟩,hj⟩ := g
  refine ⟨j ∘ i,⟨l ∘ f,.seq hf hl,?_⟩,fun x => (hi x).trans (hj _)⟩
  intro x
  simp only [Function.comp_apply, ef, el]

theorem complete_of {P : Language X} {Q : Language Y} (h : Hard P)
    (r : Reduces P Q) (m : InNP Q) : Complete Q :=
  ⟨m,fun L hL => (h L hL).trans r⟩

noncomputable section
open Certificates Fintype
open scoped Classical

def digits (n : ℕ) : Word := List.ofFn (fun i : Fin (n.log2+1) => n.testBit i.val)
def field (q : ℚ) : Word :=
  let a := digits q.num.natAbs
  let b := digits q.den
  decide (q.num < 0) :: pair a (unary b.length ++ b)

def vector {I : Type} [Fintype I] (v : I → Word) :=
  (List.ofFn fun i => v ((equivFin I).symm i)).flatten

def lpWord {I J : Type} [Fintype I] [Fintype J] (P : LP I J) :=
  unary (card I) ++ unary (card J) ++ vector fun i =>
    field (P.b i) ++ vector (fun j => field (P.A i j))

/-- The external polynomial LP theorem, for all rational matrices. -/
def PolynomialLP : Prop :=
  ∃ f, Poly f ∧ ∀ {I J : Type} [Fintype I] [Fintype J] (P : LP I J),
    f (lpWord P) = [true] ↔ P.Feasible


structure Matrix where
  rows : Type
  cols : Type
  [fr : Fintype rows]
  [fc : Fintype cols]
  data : LP rows cols
attribute [instance] Matrix.fr Matrix.fc

def Matrix.code (M : Matrix) := lpWord M.data
def Matrix.valid (M : Matrix) := M.data.Feasible

structure Test where
  R : Type
  V : Type
  [fr : Fintype R]
  [fv : Fintype V]
  A : Table R V
attribute [instance] Test.fr Test.fv

def Test.result (a : Test) (b : a.R → Bool) : Matrix :=
  { rows := Option (a.R × Bool), cols := Option a.V, data := compile a.A b }

def Same (M N : Matrix) :=
  ∃ (i : M.rows ≃ N.rows) (j : M.cols ≃ N.cols),
    (∀ a, M.data.b a = N.data.b (i a)) ∧ ∀ a b, M.data.A a b = N.data.A (i a) (j b)

theorem Same.valid {M N : Matrix} (h : Same M N) : M.valid ↔ N.valid := by
  obtain ⟨i,j,hb,ha⟩ := h
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨fun b => x (j.symm b),fun a => ?_⟩
    obtain ⟨r,rfl⟩ := i.surjective a
    rw [← hb, ← Equiv.sum_comp j]
    simpa only [ha,j.symm_apply_apply] using hx r
  · rintro ⟨x,hx⟩
    refine ⟨fun b => x (j b),fun a => ?_⟩
    rw [hb]
    have h' := hx (i a)
    rw [← Equiv.sum_comp j] at h'
    simpa only [ha] using h'

end
end Equilibrium.Complexity
