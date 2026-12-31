import Equilibrium.ThreeReplicate

/-!
# Theorem 4 with an explicit numbering of signed literals

The economic formulas are independent of the enumeration used to prove
finiteness. The positive integer labels below can therefore be computed
directly from the variable, clause, position and sign on the input tapes.
-/
namespace Equilibrium.ThreeAgents.UniformPair
noncomputable section
open Expanded Certificates
variable {X C : Type} (F : Formula X C)

def price (t : Date X C) (i : Bool) : ℚ := if i then 1 else if cl t then 2 else 1
theorem price_pos (t : Date X C) (i : Bool) : 0 < price t i := by
  unfold price
  split_ifs <;> norm_num

class Numbering (X C : Type) [Fintype X] [Fintype C] where
  num : Lit X C → ℕ
  pos : ∀ l, 0 < num l
  inj : Function.Injective num
  bound : ∀ l, num l ≤ Fintype.card (Lit X C)

variable [Fintype X] [Fintype C] [Numbering X C]

def code (l : Lit X C) : ℕ := Numbering.num l

def basic (t : Date X C) (h : Person) : ℚ :=
  match label F t h with
  | none => 0
  | some l => 300 * code l

def first (t : Date X C) : ℚ :=
  basic F t 0 + basic F t 1 + basic F t 2 + Verifier.delta t

theorem first_eq (t : Date X C) : (first F t : ℝ) = W F code t := by
  have ht (h : Person) : (basic F t h : ℝ) = start F code t h := by
    unfold basic start
    cases label F t h <;> simp [base]
  have hg : (Verifier.delta t : ℝ) = gap t := by
    rcases t with _|_|_ <;> norm_num [Verifier.delta,gap]
  simp [first,W,ht,hg]

def pay (t : Date X C) (h : Person) : ℚ :=
  match label F t h with
  | none => 3
  | some l => price t false * (300 * code l) + (300 * code l + 150)

def second (t : Date X C) : ℚ :=
  pay F t 0 + pay F t 1 + pay F t 2 - price t false * first F t

variable (E : Type) [Fintype E]
def stock (t : Date X C) (i : Bool) : ℚ :=
  if i then Verifier.factor E * second F t + Fintype.card E
  else Verifier.factor E * first F t + (Fintype.card E : ℚ) * (if cl t then 1 else 2)

def money (h : Person ⊕ E) (t : Date X C) : ℚ :=
  match h with
  | .inl i => Verifier.factor E * pay F t ((Verifier.permutation F t).symm i)
  | .inr _ => 3

theorem pay_main (t : Date X C) (h : Person) :
    (money F E (.inl (who F t h)) t : ℝ) = scale E * (pay F t h : ℝ) := by
  change (((Verifier.factor E * pay F t ((Verifier.permutation F t).symm
    (Verifier.permutation F t h))) : ℚ) : ℝ) = _
  rw [Equiv.symm_apply_apply]
  simp [Verifier.factor,scale]

omit [Fintype X] [Fintype C] [Numbering X C] in
theorem bill (t : Date X C) (x : Bundle) :
    (∑ i, reals price t i * x i) = (price t false : ℝ) * x false + x true := by
  rw [Verifier.bool_sum]
  simp [reals,price]

open Verifier (Signed query fromSAT slots)
open Verifier.Replication (supplies incomes)

theorem low_eq (k n : ℕ) (t : Date X C) (G G' : Signed X C)
    (h : ∀ i j, query t = some (i,j) → G i j = G' i j) :
    let w := fun F => supplies n (stock (fromSAT F) (Fin k)) t
    let m := fun F a => incomes n (money (fromSAT F) (Fin k)) a t
    w G = w G' ∧ m G = m G' := by
  obtain ⟨hl,hm⟩ := slots t G G' h
  have he : basic (fromSAT G) t = basic (fromSAT G') t := by
    funext a
    unfold basic
    rw [hl]
  have hp : pay (fromSAT G) t = pay (fromSAT G') t := by
    funext a
    unfold pay
    rw [hl]
  have hw : stock (fromSAT G) (Fin k) t = stock (fromSAT G') (Fin k) t := by
    funext i
    simp only [stock,second,first,he,hp]
  constructor
  · funext i
    cases i <;> simp only [supplies,hw]
  · funext i
    cases i <;> simp only [incomes,money,hm,hp]

end
end Equilibrium.ThreeAgents.UniformPair
