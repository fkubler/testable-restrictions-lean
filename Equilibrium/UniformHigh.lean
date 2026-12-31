import Equilibrium.UniformPair

/-!
# Theorem 5 with explicitly numbered labels

The first supply is shared with the one-and-two construction. The price
and second-coordinate adjustments come from the common-index economy.
-/
namespace Equilibrium.ThreeAgents.UniformHigh
noncomputable section
open Expanded Certificates
open UniformPair (Numbering first first_eq)
open Verifier (factor factor_eq price price_eq permutation query fromSAT Signed slots)

variable {X C : Type} (F : Formula X C) [Fintype X] [Fintype C] [Numbering X C]

def pay (t : Date X C) (h : Person) : ℚ :=
  match label F t h with
  | none => if cl t then 14 else 7
  | some l => price t false * (300 * UniformPair.code l) + (300 * UniformPair.code l + 150)

def second (t : Date X C) : ℚ := pay F t 0 + pay F t 1 + pay F t 2 - price t false * first F t

theorem pay_eq (t : Date X C) (h : Person) : (pay F t h : ℝ) = income F UniformPair.code t h := by
  unfold pay income
  cases label F t h
  · cases h : cl t <;> norm_num
  · simp [base,price_eq]

theorem second_eq (t : Date X C) : (second F t : ℝ) = V F UniformPair.code t := by
  simp [second,V,pay_eq,price_eq,first_eq]

variable (E : Type) [Fintype E]
def stock (t : Date X C) (i : Bool) : ℚ :=
  if i then factor E * second F t + (Fintype.card E : ℚ) * (if cl t then 4 else 3)
  else factor E * first F t + (Fintype.card E : ℚ) * (if cl t then 1 else 2)

def money (h : Person ⊕ E) (t : Date X C) : ℚ :=
  match h with
  | .inl i => factor E * pay F t ((permutation F t).symm i)
  | .inr _ => if cl t then 14 else 7

theorem stock_eq (t : Date X C) (i : Bool) :
    reals (stock F E) t i = scale E * (if i then V' F UniformPair.code E t else W' F UniformPair.code E t) := by
  cases i <;>
    simp only [reals,stock,V',W',Bool.false_eq_true,if_false,if_true,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,mul_add,mul_left_comm (scale E) (Fintype.card E : ℝ),
      scalar] <;> cases h : cl t <;>
    norm_num [Labels.qty,Labels.offset,factor_eq,first_eq,second_eq]

theorem pay_main (t : Date X C) (i : Person) :
    (money F E (.inl (who F t i)) t : ℝ) = scale E * income F UniformPair.code t i := by
  change (money F E (.inl (permutation F t i)) t : ℝ) = _
  simp [money, factor_eq,pay_eq]

theorem pay_extra (t : Date X C) (i : E) :
    (money F E (.inr i) t : ℝ) = scale E * smallIncome E t := by
  rw [small_scaled]
  cases h : cl t <;> norm_num [money,h]

theorem high_eq (k : ℕ) (t : Date X C) (G G' : Signed X C)
    (h : ∀ i j, query t = some (i,j) → G i j = G' i j) :
    stock (fromSAT G) (Fin k) t = stock (fromSAT G') (Fin k) t ∧
      (fun a => money (fromSAT G) (Fin k) a t) =
       fun a => money (fromSAT G') (Fin k) a t := by
  obtain ⟨hl,hm⟩ := slots t G G' h
  have he : UniformPair.basic (fromSAT G) t = UniformPair.basic (fromSAT G') t := by
    funext a
    unfold UniformPair.basic
    rw [hl]
  have hp : pay (fromSAT G) t = pay (fromSAT G') t := by
    funext a
    unfold pay
    rw [hl]
  constructor
  · funext i
    simp only [stock,second,first,he,hp]
  · funext i
    cases i <;> simp only [money,hm,hp]

end
end Equilibrium.ThreeAgents.UniformHigh
