import Equilibrium.ThreeReplicate

/-! Theorem 4 at the restricted price pair. The labels of Appendix J also
work for relative prices one and two if the inactive income is set to three. -/
namespace Equilibrium.ThreeAgents.PairPrices
noncomputable section
open Expanded Certificates
variable {X C : Type} (F : Formula X C)

def price (t : Date X C) (i : Bool) : ℚ := if i then 1 else if cl t then 2 else 1
theorem price_pos (t : Date X C) (i : Bool) : 0 < price t i := by
  unfold price
  split_ifs <;> norm_num

variable [Fintype X] [Fintype C]
def pay (t : Date X C) (h : Person) : ℚ :=
  match label F t h with
  | none => 3
  | some l => price t false * (300 * code l) + (300 * code l + 150)

def second (t : Date X C) : ℚ :=
  pay F t 0 + pay F t 1 + pay F t 2 - price t false * Verifier.first F t

variable (E : Type) [Fintype E]
def stock (t : Date X C) (i : Bool) : ℚ :=
  if i then Verifier.factor E * second F t + Fintype.card E
  else Verifier.factor E * Verifier.first F t + (Fintype.card E : ℚ) * (if cl t then 1 else 2)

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

omit [Fintype X] [Fintype C] in
theorem bill (t : Date X C) (x : Bundle) :
    (∑ i, reals price t i * x i) = (price t false : ℝ) * x false + x true := by
  rw [Verifier.bool_sum]
  simp [reals,price]

end
end Equilibrium.ThreeAgents.PairPrices
