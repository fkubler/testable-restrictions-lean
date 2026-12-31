import Equilibrium.StackNormal
import Equilibrium.StackMachine
import Equilibrium.ProgramCost

/-! Flattening finite compositions. The machine is chosen before the input.
It must respect its polynomial clock on every word. -/
namespace Equilibrium.Complexity

def Clocked (M : Machine) (a b : ℕ) (f : Word → Word) : Prop :=
  ∀ w, M.eval (budget a b w.length) w = some (f w)

theorem Poly.single {f : Word → Word} : Poly f ↔ ∃ M a b, Clocked M a b f := by
  constructor
  · intro h
    obtain ⟨I,fi,di,i,p,a,b,hp⟩ := Stack.normalize h
    letI : Fintype I := fi
    letI : DecidableEq I := di
    refine ⟨Stack.machine i p,a+1,b,fun w => ?_⟩
    obtain ⟨t,n,trace,ub,out⟩ := hp w
    have fuel : n < budget (a+1) b w.length := by
      unfold budget at *
      rw [Nat.succ_mul]
      exact ub.trans_lt (Nat.lt_add_of_pos_right (by positivity))
    exact (Stack.machine_correct i p w trace fuel).trans (congrArg some out)
  · rintro ⟨M,a,b,h⟩
    exact .machine M a b h

universe u v
variable {X : Type u} {Y : Type v} {P : Language X} {Q : Language Y}

theorem Reduces.machine (h : Reduces P Q) :
    ∃ (M : Machine) (a b : ℕ) (f : Word → Word) (r : X → Y),
      Clocked M a b f ∧ ∀ x, f (P.code x) = Q.code (r x) ∧ (P.yes x ↔ Q.yes (r x)) := by
  obtain ⟨r,⟨f,hf,ef⟩,e⟩ := h
  obtain ⟨M,a,b,run⟩ := Poly.single.mp hf
  exact ⟨M,a,b,f,r,run,fun x => ⟨ef x,e x⟩⟩

theorem InNP.machine (h : InNP P) :
    ∃ (M : Machine) (a b c k : ℕ) (f : Word → Word), Clocked M a b f ∧
      ∀ x, P.yes x ↔ ∃ z : Word, z.length ≤ budget c k (P.code x).length ∧
        f (pair (P.code x) z) = [true] := by
  obtain ⟨c,k,f,hf,e⟩ := h
  obtain ⟨M,a,b,run⟩ := Poly.single.mp hf
  exact ⟨M,a,b,c,k,f,run,e⟩

end Equilibrium.Complexity
