import Equilibrium.SepInput

/-! Generating the entries of the separable LP. Quantity and budget
constraints require only constants, signed copies and equality tests.
The same is true of the slope comparisons for additive utility. -/
namespace Equilibrium.Complexity.MatrixOrder.Sep
open GeneralEntry Certificates

variable {X : Type} {x : X → Word} {h t s : X → ℕ}
    {l : ∀ i, Input (h i) (t i) (s i)} {o : Bool}
    {j : ∀ i, Cols (h i) (t i) (s i)}

def entry {h t s : ℕ} (o eu strict : Bool) (l : Input h t s)
    (r : Rows h t s) (j : Cols h t s) (b : Bool) :=
  field (Fields.diff (data l eu) (Fields.code (Direct.sep o eu strict) (fun _ => b) r j))

theorem eqW {n : X → ℕ} {a b : ∀ i, Fin (n i)} {u v : X → Word}
    (ha : Index x a) (hb : Index x b) (hu : PT x u) (hv : PT x v) :
    PT x (fun i => if a i = b i then u i else v i) := by
  simpa only [decide_eq_true_eq,Fin.ext_iff] using PB.choose (PN.eq ha hb) hu hv

private theorem value_ite {H T S : Type} (x : Fields.Data H T S)
    (p : Prop) [Decidable p] (a b : Fields.Atom H T S) :
    Fields.Atom.value x (if p then a else b) =
    if p then a.value x else b.value x := by split <;> rfl
private theorem field_ite (p : Prop) [Decidable p] (a b : ℚ) :
    field (if p then a else b) = if p then field a else field b := by split <;> rfl

private theorem neg_ite (p : Prop) [Decidable p] (a b : ℚ) :
    -(if p then a else b) = if p then -a else -b := by split <;> rfl

local macro "unpackEntry" : tactic => `(tactic|
  simp [entry,Fields.code,Direct.sep,Direct.base,Fields.arms,Fields.diff,
    Fields.Atom.value.eq_1,Fields.Atom.value.eq_2,Fields.Atom.value.eq_3,
    Fields.Atom.value.eq_4,Fields.Atom.value.eq_5,Fields.Atom.value.eq_6,
    Fields.cst,Direct.point,Direct.total,Direct.spend,data,
    ite_and,value_ite,field_ite,neg_ite,ite_sub,sub_ite])

variable {a : ∀ i, Fin (h i)} {u v : ∀ i, Fin (t i)} {d e : ∀ i, Fin (s i)}
    (src : Source x o l) (hj : ColOK x h t s j)

include hj in
theorem quantity (ha : Index x a) (hu : Index x u) (hd : Index x d)
    (eu strict b k : Bool) :
    PT x (fun i => entry o eu strict (l i)
      (some (.inl (.inl (a i,u i,d i)),k)) (j i) b) := by
  cases hj <;> unpackEntry <;> repeat' first | assumption | apply eqW | apply PT.const

include src hj in
theorem supply (hu : Index x u) (hd : Index x d)
    (eu strict b k : Bool) :
    PT x (fun i => entry o eu strict (l i)
      (some (.inl (.inr (.inl (u i,d i))),k)) (j i) b) := by
  cases k <;> cases hj <;> unpackEntry <;>
    repeat' first | assumption | apply eqW | apply PT.const |
      exact src.supply hu hd false | exact src.supply hu hd true

include src hj in
theorem money (ha : Index x a) (hu : Index x u)
    (eu strict b k : Bool) :
    PT x (fun i => entry o eu strict (l i)
      (some (.inl (.inr (.inr (a i,u i))),k)) (j i) b) := by
  cases o <;> cases k <;> cases hj <;> unpackEntry <;>
    repeat' first | assumption | apply eqW | apply PT.const |
      exact src.income ha hu false | exact src.income ha hu true |
      exact src.price hu (by assumption) false | exact src.price hu (by assumption) true

include hj in
theorem pos (ha : Index x a) (hu : Index x u)
    (eu strict b k : Bool) :
    PT x (fun i => entry o eu strict (l i)
      (some (.inr (.inl (a i,u i)),k)) (j i) b) := by
  cases hj <;> unpackEntry <;> repeat' first | assumption | apply eqW | apply PT.const

include hj in
theorem cmpQty (ha : Index x a) (hu : Index x u) (hd : Index x d)
    (hv : Index x v) (he : Index x e) (eu strict k : Bool) :
    PT x (fun i => entry o eu strict (l i)
      (some (.inr (.inr (a i,u i,d i,v i,e i)),k)) (j i) false) := by
  cases hj <;> unpackEntry <;> repeat' first | assumption | apply eqW | apply PT.const


end Equilibrium.Complexity.MatrixOrder.Sep
