import Equilibrium.SepLoops

/-! Addressing observed and hidden-income data. In the hidden case the
market header still counts all agents but the stride of a date block is
exactly twice the number of goods. -/
namespace Equilibrium.Complexity.MatrixOrder.Sep
open GeneralEntry Certificates

def width (o : Bool) (n : ℕ) := if o then n else 0
def compact {h t s : ℕ} (o : Bool) (l : Input h t s) : Input (width o h) t s :=
  match o with
  | true => l
  | false => ⟨l.p,l.w,fun a => Fin.elim0 a⟩

def code (o : Bool) (r : Raw) :=
  pair (header r.h r.s r.t ++ (fields (compact o r.l)).flatten) r.z

theorem encoded {h t s : ℕ} (m : Model) (l : Input h t s) (z : Word) :
    pair (source m l) z = code m.observed ⟨h,t,s,l,z⟩ := by
  cases m with
  | general => rw [source_fields]; rfl
  | separable eu strict => exact congrArg (fun w => pair w z) (source_fields l)
  | hidden =>
    simp [code,source,Model.observed,compact,fields,List.flatten_flatten,List.map_ofFn,
      Function.comp_def,block,pairs,width]

theorem parse (o : Bool) :
    PN (code o) Raw.h ∧ PN (code o) Raw.t ∧ PN (code o) Raw.s ∧
    PT (code o) (fun d => (fields (compact o d.l)).flatten) ∧ PT (code o) Raw.z := by
  let f (d : Raw) := header d.h d.s d.t ++ (fields (compact o d.l)).flatten
  have ht := PT.refl (code o)
  have left := PT.left (f := f) (g := Raw.z) ht
  have right := PT.right (f := f) (g := Raw.z) ht
  simp only [f,header,List.append_assoc] at left
  have r := PT.natTail (n := Raw.h) left
  have u := PT.natTail (n := Raw.s) r
  exact ⟨PT.natHead left, PT.natHead u, PT.natHead r, PT.natTail u, right⟩

variable {X : Type} {x : X → Word} {h t s : X → ℕ}
    {l : ∀ i, Input (h i) (t i) (s i)} {o : Bool}

structure Source (x : X → Word) (o : Bool) {h t s : X → ℕ}
    (l : ∀ i, Input (h i) (t i) (s i)) : Prop where
  sizeH : PN x h
  sizeS : PN x s
  payload : PT x (fun i => (fields (compact o (l i))).flatten)

theorem Source.stride (src : Source x o l) :
    PN x (fun i => 2*s i + width o (h i)) := by
  apply PN.add ((numPT x 2).mul src.sizeS)
  cases o
  · exact numPT x 0
  · exact src.sizeH

theorem Source.price (src : Source x o l)
    {u : ∀ i, Fin (t i)} {j : ∀ i, Fin (s i)}
    (hu : Index x u) (hj : Index x j) (neg : Bool) :
    PT x (fun i => field (signed neg ((l i).p (u i) (j i)))) := by
  have e := readPT src.payload (fun i => .price (u i) (j i)) neg
    ((PN.mul hu src.stride).add ((numPT x 2).mul hj))
  simp only [write_correct,Instruction.value,Address.read,data] at e
  cases o <;> exact e

theorem Source.supply (src : Source x o l)
    {u : ∀ i, Fin (t i)} {j : ∀ i, Fin (s i)}
    (hu : Index x u) (hj : Index x j) (neg : Bool) :
    PT x (fun i => field (signed neg ((l i).w (u i) (j i)))) := by
  have e := readPT src.payload (fun i => .supply (u i) (j i)) neg
    ((PN.mul hu src.stride).add (((numPT x 2).mul hj).add (numPT x 1)))
  simp only [write_correct,Instruction.value,Address.read,data] at e
  cases o <;> exact e

theorem Source.income (src : Source x true l)
    {a : ∀ i, Fin (h i)} {u : ∀ i, Fin (t i)}
    (ha : Index x a) (hu : Index x u) (neg : Bool) :
    PT x (fun i => field (signed neg ((l i).m (a i) (u i)))) := by
  have e := readPT src.payload (fun i => .income (a i) (u i)) neg
    ((PN.mul hu src.stride).add (((numPT x 2).mul src.sizeS).add ha))
  simp only [write_correct,Instruction.value,Address.read,data] at e
  exact e

end Equilibrium.Complexity.MatrixOrder.Sep
