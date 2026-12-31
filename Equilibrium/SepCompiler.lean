import Equilibrium.SepSlope

/-!
# Matrix compilers for additive and expected-utility preferences

The additive case requires no external arithmetic procedure. For the two
expected-utility models the only remaining numerical operation on rational
fields is a difference multiplied by the number of states.
-/
namespace Equilibrium.Complexity
open Certificates

namespace MatrixOrder.Sep

def line (o eu strict : Bool) (d : Raw) (r : Rows d.h d.t d.s) (j : Cols d.h d.t d.s) :=
  entry o eu strict d.l r j (guess d.z r)

private theorem local_entry (o eu strict : Bool) (d : Raw)
    (r : Rows d.h d.t d.s) (j : Cols d.h d.t d.s) :
    field (Fields.diff (data d.l eu) (Fields.code (Direct.sep o eu strict)
      (select (sepList d.h d.t d.s).items d.z) r j)) = line o eu strict d r j := by
  rcases r with _|⟨r,k⟩
  · rcases j with _|_|j <;> rfl
  · rfl

theorem emit_eq (o eu strict : Bool) (d : Raw) :
    run (sepList d.h d.t d.s) (data d.l eu) (Direct.sep o eu strict) d.z =
      unary (rowList d.h d.t d.s).items.length ++ unary (varList d.h d.t d.s).opt.items.length ++
      chunks (rowList d.h d.t d.s).items (fun r =>
        stream d.h d.t d.s (line o eu strict d r)) := by
  simp only [run,emit,Fields.matrix,local_entry,rowList,stream]

theorem buildPT (o eu strict : Bool) (arith : eu = true → ScaledDifference) :
    PT (code o) (fun d =>
      run (sepList d.h d.t d.s) (data d.l eu) (Direct.sep o eu strict) d.z) := by
  simp only [emit_eq]
  obtain ⟨hh,ht,hs,hl,hz⟩ := parse o
  obtain ⟨a,b⟩ := sizesPT hh ht hs
  apply PT.append (PT.append a b)
  apply rowsPT hh ht hs
  intro Y y u hu r hr
  apply colsPT (f := fun i => line o eu strict (u i) (r i))
    (pn_lift hh u hu) (pn_lift ht u hu) (pn_lift hs u hu)
  intro Z z v hv j hj
  have hw := pt_lift hu v hv
  have src : Source z o (fun i => (u (v i)).l) :=
    ⟨pn_lift hh (u ∘ v) hw,pn_lift hs (u ∘ v) hw,pt_lift hl (u ∘ v) hw⟩
  exact entryPT src hj (hr.down v hv) eu strict arith
    (pt_lift hz (u ∘ v) hw) (pn_lift ht (u ∘ v) hw)

theorem sepBuilder (eu strict : Bool) (arith : eu = true → ScaledDifference) :
    Builder (.separable eu strict) := by
  obtain ⟨p,hp,e⟩ := buildPT true eu strict arith
  refine ⟨p,hp,fun {h t s} l z => ?_⟩
  rw [encoded]
  exact e ⟨h,t,s,l,z⟩

theorem hiddenBuilder (arith : ScaledDifference) : Builder .hidden := by
  obtain ⟨p,hp,e⟩ := buildPT false true true (fun _ => arith)
  refine ⟨p,hp,fun {h t s} l z => ?_⟩
  rw [encoded]
  exact e ⟨h,t,s,l,z⟩

end MatrixOrder.Sep

variable (H S : Type) [Fintype H] [Fintype S]

/-- Additive, with observed incomes and arbitrary weak/strict flag. -/
theorem additive_compiler (strict : Bool) : Compiler H S (.separable false strict) :=
  MatrixOrder.compiler (MatrixOrder.Sep.sepBuilder false strict (by simp))

theorem eu_compiler (strict : Bool) (arith : ScaledDifference) :
    Compiler H S (.separable true strict) :=
  MatrixOrder.compiler (MatrixOrder.Sep.sepBuilder true strict (fun _ => arith))

theorem hidden_compiler (arith : ScaledDifference) : Compiler H S .hidden :=
  MatrixOrder.compiler (MatrixOrder.Sep.hiddenBuilder arith)

variable [Nonempty S]

theorem additive_np (strict : Bool) (lp : PolynomialLP) :
    InNP (market H S (.separable false strict)) :=
  inNP _ lp (additive_compiler H S strict)

theorem eu_np (strict : Bool) (lp : PolynomialLP) (arith : ScaledDifference) :
    InNP (market H S (.separable true strict)) :=
  inNP _ lp (eu_compiler H S strict arith)

theorem hidden_np (lp : PolynomialLP) (arith : ScaledDifference) :
    InNP (market H S .hidden) :=
  inNP _ lp (hidden_compiler H S arith)

end Equilibrium.Complexity
