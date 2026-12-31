import Equilibrium.Enumerate
import Equilibrium.UnaryOps

/-!
# Uniform encoding of a list of lookup cells

The outside loop runs over the addresses of cells. Each cell has an
inside loop over signed literals. Both lengths are computed from the
input word, and no bound on a response length is needed as a premise.
-/
namespace Equilibrium.Complexity
open Stack Reader Reader.R

section Basic
variable {X : Type*} {x w : X → Word} {m n : X → ℕ}

theorem PT.length (h : PT x w) : PN x (fun i => (w i).length) := by
  apply PT.natHead (w:=fun i => w i ++ w i)
  simpa only [pair,List.append_assoc] using h.both h

theorem PT.delimit (h : PT x w) :
    PT x (fun i => Complexity.delimit (w i)) :=
  PT.append h.length h

/-- Subtraction stops at zero. Once the source reaches the trailing
false bit, the remaining counter ticks leave this bit untouched. -/
private def subtractLoop : C :=
  .loop (live len) (.step (fun h =>
    op (if bit src h then .pop else .keep) .keep .keep .keep .keep .pop))

private theorem subtract_ok (m n : ℕ) :
    Cost subtractLoop (s (unary m) [] [] [] [] (ones n))
      (s (unary (m-n)) [] [] [] [] []) (2*n+1) := by
  induction n generalizing m with
  | zero => rw [Nat.sub_zero]; exact Cost.stop rfl
  | succ n ih =>
    rw [show ones (n+1) = true::ones n by simp [ones,List.replicate_succ],
        show m - (n+1) = m - 1 - n by omega]
    refine (Cost.more (by rfl) (k:=1) ?_ (ih (m-1))).le (by omega)
    apply Cost.step
    cases m with
    | zero => funext j; cases j <;> rfl
    | succ m =>
      rw [unarySucc,Nat.add_sub_cancel]
      funext j; cases j <;> rfl

theorem PN.sub (a : PN x m) (b : PN x n) : PN x (fun i => m i - n i) := by
  apply (PT.append b a).trans
  obtain ⟨p,hp,e⟩ := compilePartial src (build true ;; subtractLoop) 5 1
  refine ⟨p,hp,fun i => ?_⟩
  have h := build_ok (unary (m i)) [] [] [] [] [] (n i) true
  simp only [if_true,List.append_nil] at h
  obtain ⟨k,run,hk⟩ := h.seq (subtract_ok (m i) (n i))
  have start : init src (unary (n i) ++ unary (m i)) =
      s (unary (n i) ++ unary (m i)) [] [] [] [] [] := by funext j; cases j <;> rfl
  rw [← start] at run
  exact e _ _ _ run (by simp [budget,unary]; omega)

end Basic

open MatrixOrder
variable {X : Type} {x : X → Word} {v c : X → ℕ}

/-- Enumerate exactly the positions of a word-valued array. -/
theorem ofFnPT {n : X → ℕ} (f : ∀ i, Fin (n i) → Word) (hn : PN x n)
    (body : ∀ {Y : Type} (y : Y → Word) (u : Y → X), PT y (fun i => x (u i)) →
      ∀ j : (i : Y) → Fin (n (u i)), Index y j → PT y (fun i => f (u i) (j i))) :
    PT x (fun i => (List.ofFn (f i)).flatten) := by
  simpa only [chunks,finList,List.map_ofFn,Function.comp_id] using
    singleLoop (f:=f) hn body

/-- Encode the query, followed by two self-delimited outputs for each
variable. False precedes true, consistently with Cell.code. -/
theorem cellPT (a : ∀ i, Cell (v i) (c i)) (hv : PN x v)
    (addr : PT x (fun i => (a i).address.elim [false] fun ij =>
      true :: (unary ij.1.val ++ unary (tag ij.2))))
    (out : ∀ {Y : Type} (y : Y → Word) (u : Y → X), PT y (fun i => x (u i)) →
      ∀ j : (i : Y) → Idx (v (u i)), Index y j → ∀ b : Bool,
        PT y (fun i => (a (u i)).out (j i,b))) :
    PT x (fun i => (a i).code) := by
  have one : PN x (fun _ => 1) := PT.const x (unary 1)
  let f (i : X) (j : Idx (v i)) :=
    delimit ((a i).out (j,false)) ++ delimit ((a i).out (j,true))
  refine addr.append (ofFnPT f (hv.add one) ?_)
  intro Y y u hu j hj
  exact (out y u hu j hj false).delimit.append (out y u hu j hj true).delimit

/-- Prefix and cells together give the exact lookup code. Each iteration
receives a zero-based index into the list of cells. -/
theorem lookupPT (l : ∀ i, Lookup (v i) (c i))
    (pre : PT x (fun i => (l i).pre)) (size : PN x (fun i => (l i).cells.length))
    (body : ∀ {Y : Type} (y : Y → Word) (u : Y → X), PT y (fun i => x (u i)) →
      ∀ j : (i : Y) → Fin (l (u i)).cells.length, Index y j →
        PT y (fun i => ((l (u i)).cells.get (j i)).code)) :
    PT x (fun i => (l i).code) := by
  let f (i : X) (j : Fin (l i).cells.length) := ((l i).cells.get j).code
  have h := ofFnPT f size body
  have eq (i : X) : List.ofFn (f i) = (l i).cells.map Cell.code :=
    List.ofFn_getElem_eq_map (l i).cells Cell.code
  simp only [eq] at h
  exact (pre.delimit.append size).append h

/-- Dimension-based table encoders suffice: the machine reads the two
initial unary fields and pairs the generated table with the original input. -/
theorem prepare_of_lookupPT {H S : Type} [Fintype H] [Fintype S]
    (d : Family H S) (a : Model)
    (table : ∀ {Y : Type} (y : Y → Word) (v c : Y → ℕ), PN y v → PN y c →
      PT y (fun i => ((d (v i) (c i)).lookup a).code)) : Prepare d a := by
  let src : Instance → Word := fun i => satWord i.G
  let body (i : Instance) := (List.ofFn fun j =>
    literalWord (i.G j .a) ++ literalWord (i.G j .b) ++ literalWord (i.G j .c)).flatten
  have h : PT src (fun i => unary i.v ++ (unary i.c ++ body i)) := by
    apply (PT.refl src).changeOut
    intro i
    exact List.append_assoc _ _ _
  have g := table src Instance.v Instance.c h.natHead h.natTail.natHead
  obtain ⟨p,hp,e⟩ := (PT.refl src).both g
  exact ⟨p,hp,fun {v c} G => e ⟨v,c,G⟩⟩

end Equilibrium.Complexity
