import Equilibrium.ThreeVerifier

/-!
# One literal per date for Theorems 4 and 5

The label of each link date uses one literal. At an auxiliary variable
date the permutation of the three permanent people can also depend on
one literal. All other dates are constant for fixed dimensions.
-/
namespace Equilibrium.ThreeAgents.Verifier
noncomputable section
open Reductions
variable {X C : Type}

def query : Date X C → Option (C × Pos)
  | .inl (.inr (i,j)) | .inr (.inr (i,j)) => some (i,position j)
  | .inl (.inl _) | .inr (.inl _) => none

abbrev Signed (X C : Type) := C → Pos → X × Bool

theorem slots (t : Date X C) (G G' : Signed X C)
    (h : ∀ i j, query t = some (i,j) → G i j = G' i j) :
    label (fromSAT G) t = label (fromSAT G') t ∧
    permutation (fromSAT G) t = permutation (fromSAT G') t := by
  have data :
      label (fromSAT G) t = label (fromSAT G') t ∧
      who (fromSAT G) t = who (fromSAT G') t := by
    rcases t with ((x|⟨i,j⟩)|i|⟨i,j⟩)
    · exact ⟨rfl,rfl⟩
    · have eq := h i (position j) rfl
      refine ⟨rfl,?_⟩
      simp only [who, left, right, owner, fromSAT, eq]
    · exact ⟨rfl,rfl⟩
    · have eq := h i (position j) rfl
      constructor
      · funext a
        simp only [label, old, fromSAT, eq]
      · simp only [who, left, right, fromSAT, eq]
  exact ⟨data.1,Equiv.ext (fun i => congrFun data.2 i)⟩

variable [Fintype X] [Fintype C] (E : Type) [Fintype E]

/-- The output row contains both prices, both supplies, permanent incomes
and the two objective weights. -/
def dateData (eu : Bool) (G : Signed X C) (t : Date X C) :=
  (price t, stock (fromSAT G) E t, fun h => money (fromSAT G) E h t, weights eu t)

theorem local_data (eu : Bool) (t : Date X C) (G G' : Signed X C)
    (h : ∀ i j, query t = some (i,j) → G i j = G' i j) :
    dateData E eu G t = dateData E eu G' t := by
  obtain ⟨hl,hm⟩ := slots t G G' h
  have startEq : basic (fromSAT G) t = basic (fromSAT G') t := by
    funext a
    unfold basic
    rw [hl]
  have payEq : pay (fromSAT G) t = pay (fromSAT G') t := by
    funext a
    unfold pay
    rw [hl]
  have incomeEq : (fun a => money (fromSAT G) E a t) =
      fun a => money (fromSAT G') E a t := by
    funext a
    cases a <;> simp only [money,hm,payEq]
  have stockEq : stock (fromSAT G) E t = stock (fromSAT G') E t := by
    funext g
    simp only [stock,second,first,startEq,payEq]
  unfold dateData
  rw [incomeEq,stockEq]

/-- A version that replaces the input array by a constant array built
from one optional read. For dates without a lookup any default works. -/
theorem one_read (eu : Bool) (G : Signed X C) (t : Date X C) (fallback : X × Bool) :
    let a := (query t).elim fallback (fun ij => G ij.1 ij.2)
    dateData E eu G t = dateData E eu (fun _ _ => a) t := by
  intro a
  apply local_data E eu t G
  intro i j e
  simp [a,e]

end
end Equilibrium.ThreeAgents.Verifier
