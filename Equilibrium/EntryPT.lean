import Equilibrium.Layout
import Equilibrium.UnaryOps

/-!
# Polynomial-time selection of an individual field in the general model

The argument uses polynomial-time comparisons of unary indices and
selection of a signed input field. Selector tests depend only on indices,
the row type and a single guess bit.
-/
namespace Equilibrium.Complexity.MatrixOrder
open Certificates GeneralEntry

variable {X : Type} {x : X → Word} {h t s : X → ℕ}
  {l : ∀ i, Input (h i) (t i) (s i)}
  {r : ∀ i, Rows (h i) (t i) (s i)}
  {j : ∀ i, Cols (h i) (t i) (s i)}
  {b : X → Bool}

namespace Entry
open Fields (Atom Rule FormCode)

def asAtom {H T S : Type} : Address H T S → Atom H T S
  | .price u k => .price u k
  | .supply u k => .supply u k
  | .income a u => .income a u

abbrev Item (h t s : ℕ) := Atom (Fin h) (Fin t) (Fin s)
abbrev Addr (h t s : ℕ) := Address (Fin h) (Fin t) (Fin s)

/-- A computed operand can be consumed by any operation that handles
constants and an input address given in unary. -/
def Operand (x : X → Word) (h t s : X → ℕ) (f : ∀ i, Item (h i) (t i) (s i)) :=
  ∀ k : ∀ i, Item (h i) (t i) (s i) → Word,
    PT x (fun i => k i .zero) → PT x (fun i => k i .one) →
    (∀ a : ∀ i, Addr (h i) (t i) (s i), PN x (fun i => (a i).offset) →
      PT x (fun i => k i (asAtom (a i)))) →
    PT x (fun i => k i (f i))

theorem zero : Operand x h t s (fun _ => .zero) := fun _ h _ _ => h
theorem one : Operand x h t s (fun _ => .one) := fun _ _ h _ => h

theorem choose {n : X → ℕ} {u v : ∀ i, Fin (n i)}
    {f g : ∀ i, Item (h i) (t i) (s i)}
    (hu : Index x u) (hv : Index x v) (hf : Operand x h t s f) (hg : Operand x h t s g) :
    Operand x h t s (fun i => if u i = v i then f i else g i) := by
  intro k p q e
  have a := PB.choose (PN.eq hu hv) (hf k p q e) (hg k p q e)
  simpa only [apply_ite,decide_eq_true_eq,Fin.ext_iff] using a

theorem two : PN x (fun _ => 2) := PT.const _ (unary 2)
theorem unit : PN x (fun _ => 1) := PT.const _ (unary 1)

variable {a : ∀ i, Fin (h i)} {u v : ∀ i, Fin (t i)} {d : ∀ i, Fin (s i)}

theorem price (hh : PN x h) (hs : PN x s) (hu : Index x u) (hd : Index x d) :
    Operand x h t s (fun i => .price (u i) (d i)) := by
  intro k _ _ pick
  exact pick (fun i => .price (u i) (d i))
    (PN.add (PN.mul hu (PN.add (PN.mul two hs) hh)) (PN.mul two hd))

theorem supply (hh : PN x h) (hs : PN x s) (hu : Index x u) (hd : Index x d) :
    Operand x h t s (fun i => .supply (u i) (d i)) := by
  intro k _ _ pick
  exact pick (fun i => .supply (u i) (d i))
    (PN.add (PN.mul hu (PN.add (PN.mul two hs) hh)) (PN.add (PN.mul two hd) unit))

theorem income (hh : PN x h) (hs : PN x s) (ha : Index x a) (hu : Index x u) :
    Operand x h t s (fun i => .income (a i) (u i)) := by
  intro k _ _ pick
  exact pick (fun i => .income (a i) (u i))
    (PN.add (PN.mul hu (PN.add (PN.mul two hs) hh)) (PN.add (PN.mul two hs) ha))

section
variable {H T S : Type}

@[simp] theorem copyRight (a : Address H T S) :
    reduce (.zero,asAtom a) = .copy true a := by cases a <;> rfl
@[simp] theorem copyLeft (a : Address H T S) :
    reduce (asAtom a,.zero) = .copy false a := by cases a <;> rfl
@[simp] theorem bothLeft (a : Address H T S) :
    reduce (asAtom a,.one) = .zero := by cases a <;> rfl
@[simp] theorem bothRight (a : Address H T S) :
    reduce (.one,asAtom a) = .zero := by cases a <;> rfl
@[simp] theorem bothCopy (a b : Address H T S) :
    reduce (asAtom a,asAtom b) = .zero := by cases a <;> cases b <;> rfl
end

abbrev Read (x : X → Word) (l : ∀ i, Input (h i) (t i) (s i)) :=
  ∀ (a : ∀ i, Addr (h i) (t i) (s i)) (neg : Bool), PN x (fun i => (a i).offset) →
    PT x (fun i => (Instruction.copy neg (a i)).write (fields (l i)))

theorem emit_pair {f g : ∀ i, Item (h i) (t i) (s i)}
    (rd : Read x l) (hf : Operand x h t s f) (hg : Operand x h t s g) :
    PT x (fun i => (reduce (f i,g i)).write (fields (l i))) := by
  refine hf (fun i a => (reduce (a,g i)).write (fields (l i))) ?_ ?_ ?_
  · refine hg (fun i b => (reduce (.zero,b)).write (fields (l i)))
      (PT.const _ (field 0)) (PT.const _ (signField true (field 1))) ?_
    intro a ha
    simp only [copyRight]
    exact rd a true ha
  · refine hg (fun i b => (reduce (.one,b)).write (fields (l i)))
      (PT.const _ (signField false (field 1))) (PT.const _ (field 0)) ?_
    intro a _
    simp only [bothRight]
    exact PT.const _ (field 0)
  · intro a ha
    refine hg (fun i b => (reduce (asAtom (a i),b)).write (fields (l i))) ?_ ?_ ?_
    · simp only [copyLeft]
      exact rd a false ha
    · simp only [bothLeft]
      exact PT.const _ (field 0)
    · intro c _
      simp only [bothCopy]
      exact PT.const _ (field 0)


/-- An operand in a form, evaluated at this column. The right-hand side
column is handled independently by the strictness tag. -/
def Coef (x : X → Word) {h t s : X → ℕ} (j : ∀ i, Cols (h i) (t i) (s i))
    (f : ∀ i, FormCode (Fin (h i)) (Fin (t i)) (Fin (s i))) :=
  Operand x h t s (fun i => f i ((j i).getD none))

theorem cst {f : ∀ i, Item (h i) (t i) (s i)}
    (hj : ColOK x h t s j) (hf : Operand x h t s f) :
    Coef x j (fun i => Fields.cst (f i)) := by
  cases hj
  · exact hf
  · exact hf
  · exact zero
  · exact zero

theorem point_qty (hj : ColOK x h t s j) (ha : Index x a) (hu : Index x u)
    (hd : Index x d) :
    Coef x j (fun i => Direct.point (.inl (a i,u i,d i)) .one) := by
  cases hj with
  | rhs => exact zero
  | scale => exact zero
  | rank => simp [Coef,Direct.point,zero]
  | qty hp hq hr =>
    simp [Coef,Direct.point,ite_and]
    exact choose hp ha (choose hq hu (choose hr hd one zero) zero) zero

theorem point_rank (hj : ColOK x h t s j) (ha : Index x a) (hu : Index x u) :
    Coef x j (fun i => Direct.point (.inr (a i,u i)) .one) := by
  cases hj with
  | rhs => exact zero
  | scale => exact zero
  | qty => simp [Coef,Direct.point,zero]
  | rank hp hq =>
    simp [Coef,Direct.point,ite_and]
    exact choose hp ha (choose hq hu one zero) zero

theorem total (hj : ColOK x h t s j) (hu : Index x u) (hd : Index x d) :
    Coef x j (fun i => Direct.total (u i) (d i)) := by
  cases hj with
  | rhs => exact zero
  | scale => exact zero
  | rank => exact zero
  | qty _ hq hr => exact choose hq hu (choose hr hd one zero) zero

theorem spend (hj : ColOK x h t s j) (hh : PN x h) (hs : PN x s)
    (ha : Index x a) (hu : Index x u) (hv : Index x v) :
    Coef x j (fun i => Direct.spend (a i) (u i) (v i)) := by
  cases hj with
  | rhs => exact zero
  | scale => exact zero
  | rank => exact zero
  | qty hp hq hr => exact choose hp ha (choose hq hv (price hh hs hu hr) zero) zero

theorem row (rd : Read x l) (hj : ColOK x h t s j)
    (A : ∀ i, Rule (Fin (h i)) (Fin (t i)) (Fin (s i))) (k : Bool)
    (m : Mode) (hm : ∀ i, (A i).mode = m)
    (hl : Coef x j (fun i => (A i).left)) (hr : Coef x j (fun i => (A i).right)) :
    PT x (fun i => (reduce (Fields.arms (A i) k (j i))).write (fields (l i))) := by
  cases hj with
  | rhs =>
    simp only [Fields.arms,hm]
    cases m
    · exact PT.const _ (field 0)
    · exact PT.const _ (signField false (field 1))
    · exact PT.const _ (field 0)
  | scale | qty | rank =>
    by_cases q : m = .equal ∧ k = true
    · simp only [Fields.arms,hm,q,if_true]
      exact emit_pair rd hl hr
    · simp only [Fields.arms,hm,q,if_false]
      exact emit_pair rd hr hl

theorem fixed (hr : RowOK x h t s r) (hj : ColOK x h t s j)
    (rd : Read x l) (hh : PN x h) (hs : PN x s) (b : Bool) :
    PT x (fun i => (instruction (r i) (j i) b).write (fields (l i))) := by
  cases hr with
  | start =>
    cases hj
    · exact PT.const _ (signField false (field 1))
    · exact PT.const _ (signField false (field 1))
    · exact PT.const _ (field 0)
    · exact PT.const _ (field 0)
  | qty ha hu hd k =>
    simp only [instruction,Fields.code]
    exact row rd hj _ k .weak (fun _ => rfl) (cst hj zero) (point_qty hj ha hu hd)
  | supply hu hd k =>
    simp only [instruction,Fields.code]
    exact row rd hj _ k .equal (fun _ => rfl) (total hj hu hd)
      (cst hj (supply hh hs hu hd))
  | money ha hu k =>
    simp only [instruction,Fields.code]
    exact row rd hj _ k .equal (fun _ => rfl) (spend hj hh hs ha hu hu)
      (cst hj (income hh hs ha hu))
  | cmp ha hu hv q k =>
    cases b
    · simp only [instruction,Fields.code]
      exact row rd hj _ k (if q then .weak else .strict) (fun _ => rfl)
        (cst hj (income hh hs ha hu)) (spend hj hh hs ha hu hv)
    · simp only [instruction,Fields.code]
      exact row rd hj _ k (if q then .strict else .weak) (fun _ => rfl)
        (point_rank hj ha hv) (point_rank hj ha hu)

end Entry

theorem entryPT (hr : RowOK x h t s r) (hj : ColOK x h t s j) (hb : PB x b)
    (read : ∀ (a : ∀ i, Address (Fin (h i)) (Fin (t i)) (Fin (s i))) (neg : Bool),
      PN x (fun i => (a i).offset) →
      PT x (fun i => (Instruction.copy neg (a i)).write (fields (l i))))
    (hh : PN x h) (hs : PN x s) :
    PT x (fun i => (instruction (r i) (j i) (b i)).write (fields (l i))) := by
  have choice := hb.choose (Entry.fixed hr hj read hh hs true) (Entry.fixed hr hj read hh hs false)
  convert choice using 1
  funext i
  cases b i <;> rfl

end Equilibrium.Complexity.MatrixOrder

