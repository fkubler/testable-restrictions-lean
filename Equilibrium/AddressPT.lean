import Equilibrium.Layout
import Equilibrium.UnaryOps
import Equilibrium.ReadField
import Equilibrium.RowRank

/-! Binding the field reader and the guessed-bit lookup to the general
matrix builder. Addresses index fields, independently of bit lengths. -/
namespace Equilibrium.Complexity.MatrixOrder
open GeneralEntry Certificates

variable {X : Type} {x : X → Word} {h t s : X → ℕ}
    {l : ∀ i, Input (h i) (t i) (s i)}

/-- The flat input is an actual sequence of canonical rational encodings,
with prices and supplies interleaved before incomes at each date. -/
def rationals {u v w : ℕ} (y : Input u v w) : List ℚ :=
  (List.ofFn fun j =>
    (List.ofFn fun i => [y.p j i,y.w j i]).flatten ++
      List.ofFn fun k => y.m k j).flatten

theorem map_fields {u v w : ℕ} (y : Input u v w) :
    (rationals y).map field = fields y := by
  simp [rationals,fields,block,pairs,List.map_flatten,List.map_ofFn,Function.comp_def]
  rfl

/-- Copy the addressed field with optional sign change. The reader's
result is the canonical code even when the input is zero. -/
theorem readPT (hl : PT x (fun i => (fields (l i)).flatten))
    (a : ∀ i, Address (Fin (h i)) (Fin (t i)) (Fin (s i))) (neg : Bool)
    (ha : PN x (fun i => (a i).offset)) :
    PT x (fun i => (Instruction.copy neg (a i)).write (fields (l i))) := by
  obtain ⟨f,hf,read⟩ := ReadField.polynomial
  apply (PT.append ha ((PT.const x [neg]).append hl)).trans
  refine ⟨f,hf,fun i => ?_⟩
  have valid : (a i).offset < (rationals (l i)).length := by
    rw [← List.length_map (f:=field),map_fields,fields_length]
    exact (a i).offset_lt
  simp only [Instruction.write,← map_fields,List.getElem?_map,List.getElem?_eq_getElem valid]
  change f _ = signField neg (field ((rationals (l i))[(a i).offset]))
  rw [sign_field]
  exact read _ _ neg valid

private theorem guessSome {z : X → Word} (hz : PT x z)
    (r : ∀ i, GeneralRows (Fin (h i)) (Fin (t i)) (Fin (s i))) (b : Bool)
    (hr : PN x (fun i => genIndex (r i))) :
    PB x (fun i => guessBit (select (genList (h i) (t i) (s i)).items (z i))
      (some (r i,b))) := by
  simp only [guessBit,select_gen]
  exact hz.getBit hr

/-- The arithmetic rank of each logical row gives the index of its bit.
The two orientations use the same bit. The initial row uses false. -/
theorem guessPT {r : ∀ i, Rows (h i) (t i) (s i)} {z : X → Word}
    (hr : RowOK x h t s r) (hz : PT x z) (hh : PN x h) (ht : PN x t) (hs : PN x s) :
    PB x (fun i => guessBit (select (genList (h i) (t i) (s i)).items (z i)) (r i)) := by
  cases hr with
  | start => exact PT.const x [false]
  | qty ha hu hj b =>
    apply guessSome hz _ b
    exact (((PN.mul ha ht).add hu).mul hs).add hj
  | supply hu hj b =>
    apply guessSome hz _ b
    exact (((hh.mul ht).mul hs).add (PN.mul hu hs)).add hj
  | money ha hu b =>
    apply guessSome hz _ b
    exact ((((hh.mul ht).mul hs).add (ht.mul hs)).add (PN.mul ha ht)).add hu
  | cmp ha hu hv k b =>
    apply guessSome hz _ b
    have two : PN x (fun _ => 2) := PT.const x (unary 2)
    have bit : PN x (fun _ => if k then 1 else 0) := PT.const x (unary _)
    have base := (((hh.mul ht).mul hs).add (ht.mul hs)).add (hh.mul ht)
    exact (base.add (((((PN.mul ha ht).add hu).mul ht).add hv).mul two)).add bit

end Equilibrium.Complexity.MatrixOrder
