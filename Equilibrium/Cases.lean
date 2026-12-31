import Equilibrium.Design
import Equilibrium.HiddenLocal
import Equilibrium.SeparableLocal
import Equilibrium.ThreeReplicate

/-!
# Complexity of the fixed-dimensional market tests

The five classifications use the same signed source language and binary
machine model. All economic equivalences and locality lemmas are independent
of the machine hypotheses.
-/
namespace Equilibrium.Complexity
noncomputable section
open Reductions Reduction
open scoped Classical
instance : Nonempty Pos := ⟨.a⟩

private theorem eqRow {S H : Type} [Fintype S] [Fintype H] (o : Bool)
    {p w p' w' : S → ℚ} {m m' : H → ℚ}
    (hp : ∀ i, p i = p' i) (hw : ∀ i, w i = w' i) (hm : ∀ h, m h = m' h) :
    rowWord o p w m = rowWord o p' w' m' := by rw [funext hp, funext hw, funext hm]

namespace Four
open D D.RankVerifier D.RankLocal D.Replication

def baseline (v c : ℕ) : Form v c := fun _ _ => (0,false)

def design (n : ℕ) : Family Bool (Goods n) := fun v c =>
  { D := Date (baseline v c)
    query := fun t => query t.val
    T := fun G => Date G
    idx := fun G => relabel (baseline v c) G
    p := fun G => (synthesize G n).p
    w := fun G => (synthesize G n).w
    m := fun G => (synthesize G n).m
    hp := fun G => (synthesize G n).hp }

theorem faithful (n : ℕ) : Faithful (design n) .general :=
  fun _ _ G => signed_to_general G n

theorem locality (n : ℕ) : LocalFamily (design n) .general := by
  intro v c t G G' h
  obtain ⟨p,w,m⟩ := local_data G G' n (relabel (baseline v c) G t) h
  exact eqRow true p w m

theorem theorem3 (n : ℕ) (satHard : Hard sat) (lp : PolynomialLP) (read : TableReader)
    (build : Prepare (design n) .general) (write : Compiler Bool (Goods n) .general) :
    Complete (market Bool (Goods n) .general) :=
  classify _ _ (locality n) (faithful n) satHard lp read build write

end Four

namespace TwoGoods
open ThreeAgents ThreeAgents.Verifier
abbrev Agents (k : ℕ) := Person ⊕ Fin k

def design (k : ℕ) : Family (Agents k) Bool := fun v c =>
  { D := Date (Idx v) (Idx c)
    query := query
    T := fun _ => Date (Idx v) (Idx c)
    idx := fun _ => Equiv.refl _
    p := fun _ => price
    w := fun G => stock (fromSAT G) (Fin k)
    m := fun G => money (fromSAT G) (Fin k)
    hp := fun _ => price_pos }

theorem separable (k : ℕ) (eu strict : Bool) : Faithful (design k) (.separable eu strict) := by
  intro v c G
  have hw : (weights (X := Idx v) (C := Idx c) eu) =
      fun _ => weight Bool eu := by
    funext t i
    simp [weight,weights]
  have h := sat_separable G k eu strict
  rw [hw] at h
  exact h

theorem locality (k : ℕ) (a : Model) : LocalFamily (design k) a := by
  intro v c t G G' h
  have e := local_data (Fin k) false t G G' h
  simp only [dateData,Prod.mk.injEq,true_and,and_true] at e
  exact eqRow a.observed (fun _ => rfl) (congrFun e.1) (congrFun e.2)

theorem theorem5 (k : ℕ) (eu strict : Bool)
    (satHard : Hard sat) (lp : PolynomialLP) (read : TableReader)
    (build : Prepare (design k) (.separable eu strict))
    (write : Compiler (Agents k) Bool (.separable eu strict)) :
    Complete (market (Agents k) Bool (.separable eu strict)) :=
  classify _ _ (locality k _) (separable k eu strict) satHard lp read build write

open Replication
def expanded (k n : ℕ) : Family (Agents k) (Goods n) := fun v c =>
  { D := Date (Idx v) (Idx c)
    query := query
    T := fun _ => Date (Idx v) (Idx c)
    idx := fun _ => Equiv.refl _
    p := fun _ => prices n price
    w := fun G => supplies n (stock (fromSAT G) (Fin k))
    m := fun G => incomes n (money (fromSAT G) (Fin k))
    hp := fun _ => positive_prices n price_pos }

theorem general (k n : ℕ) : Faithful (expanded k n) .general :=
  fun _ _ G => Replication.signed G k n

theorem expanded_locality (k n : ℕ) : LocalFamily (expanded k n) .general := by
  intro v c t G G' h
  have e := Replication.local_data k n t G G' h
  simp only [Replication.row,Prod.mk.injEq,true_and,and_true] at e
  exact eqRow true (fun _ => rfl) (congrFun e.1) (congrFun e.2)

theorem theorem4 (k n : ℕ) (satHard : Hard sat) (lp : PolynomialLP) (read : TableReader)
    (build : Prepare (expanded k n) .general) (write : Compiler (Agents k) (Goods n) .general) :
    Complete (market (Agents k) (Goods n) .general) :=
  classify _ _ (expanded_locality k n) (general k n) satHard lp read build write

end TwoGoods


namespace Multi
open K.More.Encoded

def design (k n : ℕ) : Family (Bool ⊕ Fin k) (Pos ⊕ Fin n) := fun v c =>
  { D := Dates (Idx v) (Idx c)
    query := query
    T := fun _ => Dates (Idx v) (Idx c)
    nt := fun _ => ⟨.occ (.inr none) .a⟩
    idx := fun _ => Equiv.refl _
    p := fun G => prices (mono G)
    w := fun G => supplies (mono G) (Fin k)
    m := fun _ => incomes (Fin n)
    hp := fun G => price_pos_q (mono G) }

theorem faithful (k n : ℕ) (eu strict : Bool) :
    Faithful (design k n) (.separable eu strict) :=
  fun _ _ G => (signed_iff G (Fin k) (Fin n) eu strict).symm

theorem locality (k n : ℕ) (eu strict : Bool) :
    LocalFamily (design k n) (.separable eu strict) := by
  intro v c t G G' h
  obtain ⟨p,w,m,_⟩ := local_data (Fin k) (Fin n) eu t G G' h
  exact eqRow true p w m

theorem theorem6 (k n : ℕ) (eu strict : Bool)
    (satHard : Hard sat) (lp : PolynomialLP) (read : TableReader)
    (build : Prepare (design k n) (.separable eu strict))
    (write : Compiler (Bool ⊕ Fin k) (Pos ⊕ Fin n) (.separable eu strict)) :
    Complete (market (Bool ⊕ Fin k) (Pos ⊕ Fin n) (.separable eu strict)) :=
  classify _ _ (locality k n eu strict) (faithful k n eu strict) satHard lp read build write

end Multi

namespace Hidden
open N.Large N.Large.Q N.Large.Q.HiddenLocal

def design (k n : ℕ) : Family (People k) (States n) := fun v c =>
  { D := SignedDate (Idx v) (Idx c) k
    query := query
    T := fun _ => SignedDate (Idx v) (Idx c) k
    nt := fun _ => ⟨.inl (.anchor (none,false))⟩
    idx := fun _ => Equiv.refl _
    p := fun G => price (mono G) k n
    w := fun G => supply (mono G) k n
    m := fun _ _ _ => 0
    hp := fun G => price_pos (mono G) k n }

theorem faithful (k n : ℕ) : Faithful (design k n) .hidden :=
  fun _ _ G => Q.signed G k n

theorem locality (k n : ℕ) : LocalFamily (design k n) .hidden := by
  intro v c t G G' h
  obtain ⟨p,w⟩ := local_data G G' n t h
  exact eqRow (H := People k) false (m := fun _ => 0) (m' := fun _ => 0) p w (fun _ => rfl)

theorem theorem9 (k n : ℕ)
    (satHard : Hard sat) (lp : PolynomialLP) (read : TableReader)
    (build : Prepare (design k n) .hidden) (write : Compiler (People k) (States n) .hidden) :
    Complete (market (People k) (States n) .hidden) :=
  classify _ _ (locality k n) (faithful k n) satHard lp read build write

end Hidden
end
end Equilibrium.Complexity
