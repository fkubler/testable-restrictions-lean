import Equilibrium.HiddenSize
import Equilibrium.CertificateSize

/-! Rational data in Theorem 9 and the identity with the LP verifier. -/
namespace Equilibrium.Reductions.N.Large.Q
noncomputable section
open Reduction CommonBeliefs Certificates
variable {X C : Type} [Fintype X] [Fintype C]
abbrev Date (X C : Type) (k : ℕ) := Node X C ⊕ Fin k

def block (X C : Type) [Fintype X] [Fintype C] : ℚ := 200^(4*Fintype.card (Group X C)+1)
def tiny (X C : Type) [Fintype X] [Fintype C] (k : ℕ) : ℚ :=
  1/(((k:ℚ)+1)*block X C)

def height (k : ℕ) : ℕ → ℚ
  | 0 => Fintype.card (People k) * 14 + (1:ℚ)
  | j+1 => Fintype.card (People k) * (height k j+1) + 1

theorem height_eq (k j : ℕ) : (height k j : ℝ) = CommonBeliefs.tier k j := by
  induction j with
  | zero => rw [height,CommonBeliefs.tier]; push_cast; rfl
  | succ j ih => rw [height,CommonBeliefs.tier]; push_cast; rw [ih]; rfl

variable (F : C → Pos → X) (k n : ℕ)

def raw : Date X C k → States n → ℚ
  | .inl t,.inl i => (if i = .a then 101/100 else 1) * 200^number (group F t i)
  | .inl _,.inr i => block X C * 200^i.val
  | .inr _,i => if i = a n then 5 else if i = b n then 4 else if i = c n then 1
      else 6 + ((Fintype.equivFin _ i).val : ℚ)

def price (t : Date X C k) (i : States n) := raw F k n t i / Fintype.card (States n)

def supply : Date X C k → States n → ℚ
  | .inl t,.inl i => (if i = .a then 13 else 4) / 200^number (group F t i)
  | .inl _,.inr i => 4 / (block X C * 200^i.val)
  | .inr j,i => if i = a n then tiny X C k else if i = b n then height k j.val
      else if i = c n then height k j.val + 1 else tiny X C k / (6 + (Fintype.equivFin _ i).val)

def prob (_ : States n) : ℚ := 1 / Fintype.card (States n)

theorem cast_price (t : Date X C k) (i : States n) :
    reals (price F k n) t i = prices F k n t i / Fintype.card (States n) := by
  have eq : (raw F k n t i : ℝ) = prices F k n t i := by
    cases t with
    | inl t =>
      cases i with
      | inl i =>
        simp only [raw,prices,Sum.elim_inl,mainP,Add.price,N.price,premium,scale]
        split <;> norm_num
      | inr i => simp [raw,prices,mainP,Add.price,Add.extra,block,level]
    | inr j =>
      simp only [raw,prices,Sum.elim_inr,extraP]
      split_ifs <;> push_cast <;> rfl
  simp only [reals,price,Rat.cast_div,Rat.cast_natCast,eq]

theorem cast_supply (t : Date X C k) (i : States n) :
    reals (supply F k n) t i = stock F k n t i := by
  cases t with
  | inl t =>
    cases i with
    | inl i =>
      simp only [reals,supply,stock,Sum.elim_inl,mainW,Add.supply,N.supply,scale]
      split <;> norm_num
    | inr i => simp [reals,supply,stock,mainW,Add.supply,Add.extra,block,level]
  | inr j =>
    have et : (tiny X C k : ℝ) = epsilon X C k := by simp [tiny,block,epsilon,level]
    simp only [reals,supply,stock,Sum.elim_inr,extraW]
    split_ifs <;> push_cast <;> simp only [et,height_eq]
    rfl

theorem price_pos (t : Date X C k) (i : States n) : 0 < price F k n t i := by
  have hs : (0:ℝ) < Fintype.card (States n) := by rw [(dimensions k n).2]; positivity
  have h : 0 < reals (price F k n) t i := (cast_price F k n t i).symm ▸
    div_pos (Large.positive F k n t i).1 hs
  unfold reals at h
  exact_mod_cast h

theorem prob_pos (i : States n) : 0 < prob n i := by
  unfold prob
  rw [(dimensions 0 n).2]
  positivity

end
end Equilibrium.Reductions.N.Large.Q

namespace Equilibrium.Reductions.N.Large.Q
noncomputable section
open Reduction CommonBeliefs Certificates
variable {X C : Type} [Fintype X] [Fintype C]
variable (G : C → Pos → X × Bool) (k n : ℕ)

theorem signed :
    Selection.ThreeSAT G ↔ Rational (People k) (reals (price (mono G) k n))
      (fun i => (prob n i : ℝ)) (reals (supply (mono G) k n)) := by
  rw [show reals (price (mono G) k n) = _ from funext (fun t => funext (cast_price (mono G) k n t)),
      show reals (supply (mono G) k n) = _ from funext (fun t => funext (cast_supply (mono G) k n t))]
  simp only [prob,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
  exact (signed_to_all_dimensions G k n).symm

theorem signed_verifier :
    Selection.ThreeSAT G ↔ ∃ b, verifies (sepTable (H := People k)
      (price (mono G) k n) (supply (mono G) k n) none (fun _ => prob n) true true) b :=
  (signed G k n).trans
    (hidden_iff _ _ _ _ (price_pos _ _ _) (prob_pos _))

theorem width_of_bits {q : ℚ} {d : ℕ} (h : Bits d (q : ℝ)) : Width d q := by
  obtain ⟨p,r,_,hr,lp,lr,e⟩ := h
  refine ⟨p,r,by positivity,by simpa using lp,by simpa using lr,?_⟩
  apply Rat.cast_injective (α := ℝ)
  push_cast
  exact e

theorem input_width :
    let d := signedDigits (Fintype.card X) (Fintype.card C) k n
    InputWidth d (price (mono G) k n) ∧ InputWidth d (supply (mono G) k n) ∧
    ∀ i, Width d (prob n i) := by
  intro d
  refine ⟨fun t i => width_of_bits ?_,fun t i => width_of_bits ?_,fun i => width_of_bits ?_⟩
  · change Bits d (reals (price (mono G) k n) t i)
    rw [cast_price]
    exact (signed_data_size G k n t i).1
  · change Bits d (reals (supply (mono G) k n) t i)
    rw [cast_supply]
    exact (signed_data_size G k n t i).2.1
  · simp only [prob,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
    exact (signed_data_size G k n (.inl (.anchor (none,false))) i).2.2

end
end Equilibrium.Reductions.N.Large.Q
