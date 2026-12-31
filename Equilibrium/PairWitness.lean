import Equilibrium.PairPrices

/-!
# Feasible witnesses at relative prices one and two

The first coordinate uses the same offsets as the common-index construction.
The second coordinate exhausts the modified income. Within one label the
ordinal values use a single bonus bit. Across labels both goods increase.
-/
namespace Equilibrium.ThreeAgents.PairPrices
noncomputable section
open Expanded Certificates
open Labels (Profile offset)

private def rate (c : Bool) : ℝ := if c then 2 else 1

private def bonus (p : Profile) (c : Bool) : ℝ :=
  match p with
  | .f => if c then 1 else 0
  | .tm => 0
  | _ => if c then 0 else 1

private def off (p : Profile) (c g : Bool) : ℝ :=
  if g then (if p = .inactive then 3 else 150) - rate c * offset p c false
    else offset p c false

private def goods (k : ℕ) (p : Profile) (c g : Bool) : ℝ :=
  300 * k + off p c g

private def score (k : ℕ) (p : Profile) (c : Bool) : ℝ :=
  300 * k + bonus p c

private theorem off_bound (p : Profile) (c g : Bool) :
    -9 ≤ off p c g ∧ off p c g ≤ 170 := by
  cases p <;> cases c <;> cases g <;> norm_num [off,rate,offset,
    show Profile.t3 ≠ .inactive by decide, show Profile.t5 ≠ .inactive by decide,
    show Profile.tm ≠ .inactive by decide, show Profile.f ≠ .inactive by decide]

private theorem score_bound (p : Profile) (c : Bool) :
    0 ≤ bonus p c ∧ bonus p c ≤ 1 := by
  cases p <;> cases c <;> norm_num [bonus]

private theorem goods_pos (P : ℕ → Profile) (h0 : P 0 = .inactive)
    (k : ℕ) (c g : Bool) : 0 < goods k (P k) c g := by
  rcases Nat.eq_zero_or_pos k with h|h
  · subst k
    rw [h0]
    cases c <;> cases g <;> norm_num [goods,off,rate,offset]
  · have hk : (1:ℝ) ≤ k := by exact_mod_cast h
    unfold goods
    linarith only [hk,(off_bound (P k) c g).1]

private def amount (c : Bool) (x : Bundle) := rate c * x false + x true

private theorem larger {k l : ℕ} (h : k < l) (p q : Profile) (c d : Bool) :
    amount c (goods k p c) < amount c (goods l q d) ∧ score k p c < score l q d := by
  have he : (k : ℝ) + 1 ≤ l := by exact_mod_cast h
  have gt (g : Bool) : goods k p c g < goods l q d g := by
    unfold goods
    linarith only [he,(off_bound p c g).2,(off_bound q d g).1]
  constructor
  · exact add_lt_add (mul_lt_mul_of_pos_left (gt false) (by cases c <;> norm_num [rate]))
      (gt true)
  · unfold score
    linarith only [he,(score_bound p c).2,(score_bound q d).1]

set_option maxHeartbeats 900000 in
private theorem same_label (k : ℕ) (p : Profile) (c d : Bool) :
    (amount c (goods k p d) ≤ amount c (goods k p c) → score k p d ≤ score k p c) ∧
    (amount c (goods k p d) < amount c (goods k p c) → score k p d < score k p c) := by
  cases p <;> cases c <;> cases d <;>
    norm_num [amount,rate,goods,off,offset,score,bonus] <;> first | linarith | (constructor <;> linarith)

private theorem ranked (P : ℕ → Profile) (k l : ℕ) (c d : Bool) :
    (amount c (goods l (P l) d) ≤ amount c (goods k (P k) c) →
      score l (P l) d ≤ score k (P k) c) ∧
    (amount c (goods l (P l) d) < amount c (goods k (P k) c) →
      score l (P l) d < score k (P k) c) := by
  rcases lt_trichotomy k l with h|h|h
  · have a := (larger h (P k) (P l) c d).1
    exact ⟨fun e => (not_le_of_gt a e).elim, fun e => (not_lt_of_ge a.le e).elim⟩
  · subst l
    exact same_label k _ c d
  · have a := (larger h (P l) (P k) d c).2
    exact ⟨fun _ => a.le,fun _ => a⟩

variable {X C : Type} (F : Formula X C) [Fintype X] [Fintype C]
variable (v : X → Bool) (j : C → Person)

private def slot (t : Date X C) (a : Person) : Bundle :=
  goods (number F code t a) (prof F v j t a) (cl t)

omit [Fintype X] [Fintype C] in
private theorem rate_eq (t : Date X C) : (price t false : ℝ) = rate (cl t) := by
  cases h : cl t <;> norm_num [price,rate,h]

private theorem spent (t : Date X C) (a : Person) :
    amount (cl t) (slot F v j t a) = (pay F t a : ℝ) := by
  unfold pay slot number prof
  cases label F t a with
  | none => simp [amount,goods,off]
  | some l =>
    simp [amount,goods,off,active F v j l,rate_eq]
    ring

private theorem first_market (works : ∀ i, v (F i (j i)).1 = (F i (j i)).2) (t : Date X C) :
    slot F v j t 0 false + slot F v j t 1 false + slot F v j t 2 false =
      (Verifier.first F t : ℝ) := by
  change allocation F v j code t 0 false + allocation F v j code t 1 false +
    allocation F v j code t 2 false = _
  rw [Verifier.first_eq,firstGood,firstGood,firstGood,W,← cleared F v j works]
  ring


private theorem second_market (works : ∀ i, v (F i (j i)).1 = (F i (j i)).2) (t : Date X C) :
    slot F v j t 0 true + slot F v j t 1 true + slot F v j t 2 true =
      (second F t : ℝ) := by
  simp only [second,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,rate_eq,← spent F v j,
    ← first_market F v j works,amount]
  ring

variable (E : Type) [Fintype E]

private def plan : Plan (Person ⊕ E) (Date X C) Bool
  | .inl a,t,g => scale E * slot F v j t ((Verifier.permutation F t).symm a) g
  | .inr _,t,g => goods 0 .inactive (cl t) g

private def levels : Values (Person ⊕ E) (Date X C)
  | .inl a,t =>
    let b := (Verifier.permutation F t).symm a
    score (number F code t b) (prof F v j t b) (cl t)
  | .inr _,t => score 0 .inactive (cl t)

private theorem main_slot (t : Date X C) (a : Person) (g : Bool) :
    plan F v j E (.inl (who F t a)) t g = scale E * slot F v j t a g := by
  change plan F v j E (.inl (Verifier.permutation F t a)) t g = _
  simp [plan]

private theorem clear (works : ∀ i, v (F i (j i)).1 = (F i (j i)).2)
    (t : Date X C) (g : Bool) : ∑ h, plan F v j E h t g = reals (stock F E) t g := by
  rw [Verifier.sum_slots F E]
  simp only [main_slot,← mul_add]
  cases g
  · rw [first_market F v j works]
    cases h : cl t <;> norm_num [reals,stock,plan,goods,off,offset,rate,h,Verifier.factor_eq]
  · rw [second_market F v j works]
    cases h : cl t <;> norm_num [reals,stock,plan,goods,off,offset,rate,h,Verifier.factor_eq]

private theorem bills : Budget price (some (money F E)) (plan F v j E) := by
  intro a t
  rw [bill,rate_eq]
  cases a with
  | inl a =>
    simp only [plan,money,Rat.cast_mul,Verifier.factor_eq,← spent F v j,amount]
    ring
  | inr _ =>
    cases h : cl t <;> norm_num [money,plan,goods,off,offset,rate,h]


private theorem order (P : ℕ → Profile) (h0 : P 0 = .inactive)
    (hp : ∀ t a, P (number F code t a) = prof F v j t a) :
    Certificates.Ordinal price (money F E) (plan F v j E) (levels F v j E) := by
  intro a t r
  have b : (∑ i, reals price t i * plan F v j E a t i) = (money F E a t : ℝ) :=
    bills F v j E a t
  rw [← b,bill,bill,rate_eq]
  cases a with
  | inl a =>
    let bt := (Verifier.permutation F t).symm a
    let br := (Verifier.permutation F r).symm a
    simp only [plan,slot,levels,← hp,mul_left_comm (rate (cl t)) (scale E),← mul_add,
      mul_le_mul_left (scale_pos E),mul_lt_mul_left (scale_pos E)]
    exact ranked P (number F code t bt) (number F code r br) (cl t) (cl r)
  | inr _ =>
    simpa only [h0,plan,levels,amount] using ranked P 0 0 (cl t) (cl r)

private theorem nonneg (P : ℕ → Profile) (h0 : P 0 = .inactive)
    (hp : ∀ t a, P (number F code t a) = prof F v j t a)
    (a : Person ⊕ E) (t : Date X C) (g : Bool) : 0 ≤ plan F v j E a t g := by
  cases a
  · simp only [plan,slot,← hp]
    exact (mul_pos (scale_pos E) (goods_pos P h0 _ _ _)).le
  · simpa only [plan,h0] using (goods_pos P h0 0 (cl t) g).le

theorem realize [Nonempty (Date X C)] :
    Satisfiable F → General price (stock F E) (money F E) price_pos := by
  rintro ⟨v,hv⟩
  choose j hj using hv
  have inj : Function.Injective (code (X := X) (C := C)) := by
    intro x y he
    exact (Fintype.equivFin _).injective (Fin.ext (Nat.succ.inj he))
  obtain ⟨P,h0,_,hp⟩ := coding F v j code (fun _ => Nat.succ_pos _) inj
  rw [general_iff,point_iff]
  simp only [general_check]
  exact ⟨plan F v j E, levels F v j E,
    ⟨⟨nonneg F v j E P h0 hp,clear F v j E hj⟩,bills F v j E⟩,order F v j E P h0 hp⟩

end
end Equilibrium.ThreeAgents.PairPrices

