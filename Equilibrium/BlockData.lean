import Equilibrium.Blocks
import Equilibrium.UniformDesign
import Equilibrium.HighDesign

/-! Generating the signed literal data used by the two integral reductions. -/
namespace Equilibrium.Complexity.Uniform
open MatrixOrder ThreeAgents UniformPair
noncomputable section
variable {X : Type} {x : X → Word} {v c : X → ℕ}
variable {t : (i : X) → Day (v i) (c i)} {l : (i : X) → Idx (v i)}

abbrev form {v : ℕ} (c : ℕ) (l : Idx v) (b : Bool) : Formula (Idx v) (Idx c) :=
  Verifier.fromSAT (fun _ _ => (l,b))

inductive LabelCost (x : X → Word) {v c : X → ℕ} :
    ((i : X) → Option (Sign (v i) (c i))) → Prop
  | none : LabelCost x (v:=v) (c:=c) (fun _ => Option.none)
  | some (s : (i : X) → Sign (v i) (c i)) (h : PN x (fun i => UniformPair.code (s i))) :
      LabelCost x (fun i => Option.some (s i))

theorem varCode (c : X → ℕ) (hl : Index x l) (b : Bool) :
    LabelCost x (v:=v) (c:=c) (fun i => some (.inl (l i),b)) := by
  apply LabelCost.some
  exact ((numPT x 1).add ((numPT x 2).mul hl)).add (numPT x (if b then 1 else 0))

theorem auxCode (hv : PN x v) {a : (i : X) → Idx (c i)} (ha : Index x a) (j : Person) (b : Bool) :
    LabelCost x (v:=v) (c:=c) (fun i => some (.inr (a i,j),b)) := by
  apply LabelCost.some
  have hi : PN x (fun i => (a i).val) := ha
  have r := ((hv.add (numPT x 1)).add (hi.mul (numPT x 3))).add (numPT x j.val)
  exact ((numPT x 1).add ((numPT x 2).mul r)).add (numPT x (if b then 1 else 0))

theorem Block.labelCost (ht : Block x t) (hv : PN x v) (hl : Index x l) (b : Bool) (h : Person) :
    LabelCost x (fun i => label (form (c i) (l i) b) (t i) h) := by
  cases ht with
  | variableDay _ ha =>
    by_cases e : h = 2
    · simp only [label,if_pos e]; exact .none
    · simp only [label,if_neg e]; exact varCode c ha _
  | auxiliary _ ha j =>
    by_cases e : h = 2
    · simp only [label,if_pos e]; exact .none
    · simp only [label,if_neg e]; exact auxCode hv ha j _
  | clause _ ha => exact auxCode hv ha h true
  | link _ ha j =>
    by_cases e : h = 0
    · simp only [label,if_pos e]; exact varCode c hl b
    · by_cases d : h = 1
      · simp only [label,if_neg e,if_pos d]; exact auxCode hv ha j false
      · simp only [label,if_neg e,if_neg d]; exact .none

theorem Block.same (ht : Block x t) (l : (i : X) → Idx (v i)) (b : Bool) (i j : X) :
    Verifier.permutation (form (c i) (l i) b) (t i) =
    Verifier.permutation (form (c j) (l j) b) (t j) := by
  apply Equiv.ext
  intro h
  cases ht <;> rfl

theorem Block.class (ht : Block x t) : ∃ d : Bool, ∀ i, cl (t i) = d := by
  cases ht with
  | variableDay | auxiliary => exact ⟨false,fun _ => rfl⟩
  | clause | link => exact ⟨true,fun _ => rfl⟩

theorem Block.delta (ht : Block x t) : PZ x (fun i => Verifier.delta (t i)) := by
  cases ht with
  | variableDay | auxiliary =>
    simpa only [Nat.cast_zero,zero_sub] using (PZ.const x 0).sub (PZ.one x)
  | clause => exact PZ.one x
  | link => simpa only [Nat.cast_ofNat] using PZ.const x 2

theorem Block.branch (ht : Block x t) (a b : ℕ) :
    PZ x (fun i => if cl (t i) then (a : ℚ) else b) := by
  obtain ⟨d,h⟩ := ht.class
  simp only [h]
  cases d
  · exact PZ.const x b
  · exact PZ.const x a

theorem Block.price (ht : Block x t) :
    PZ x (fun i => UniformPair.price (t i) false) := by
  simpa only [Nat.cast_ofNat,Nat.cast_one] using ht.branch 2 1

theorem Block.high (ht : Block x t) :
    PZ x (fun i => Verifier.price (t i) false) := by
  simpa only [Nat.cast_ofNat] using ht.branch 10 2

def amount {v c : ℕ} (a : Sign v c) := (300 : ℚ) * UniformPair.code a

theorem amountPT {a : ∀ i, Sign (v i) (c i)} (h : PN x (fun i => UniformPair.code (a i))) :
    PZ x (fun i => amount (a i)) := by
  simpa only [amount,Nat.cast_ofNat] using (PZ.const x 300).mul (PZ.ofNat h)

def getAmount {v c : ℕ} : Option (Sign v c) → ℚ
  | none => 0
  | some a => amount a

theorem LabelCost.basic {a : ∀ i, Option (Sign (v i) (c i))} (ha : LabelCost x a) :
    PZ x (fun i => getAmount (a i)) := by
  cases ha with
  | none => simpa only [Nat.cast_zero] using PZ.const x 0
  | some _ h => exact amountPT h

def getPay {v c : ℕ} (p d : ℚ) : Option (Sign v c) → ℚ
  | none => d
  | some a => p * amount a + (amount a + 150)

theorem LabelCost.pay {a : ∀ i, Option (Sign (v i) (c i))} (ha : LabelCost x a)
    {p d : X → ℚ} (hp : PZ x p) (hd : PZ x d) :
    PZ x (fun i => getPay (p i) (d i) (a i)) := by
  cases ha with
  | none => exact hd
  | some _ h =>
    have hh := amountPT h
    simpa only [getPay,Nat.cast_ofNat] using (hp.mul hh).add (hh.add (PZ.const x 150))

theorem Block.first (ht : Block x t) (hv : PN x v) (hl : Index x l) (b : Bool) :
    PZ x (fun i => UniformPair.first (form (c i) (l i) b) (t i)) := by
  have g (a : Person) : PZ x (fun i => UniformPair.basic (form (c i) (l i) b) (t i) a) := by
    refine (ht.labelCost hv hl b a).basic.change ?_
    intro i
    unfold UniformPair.basic
    cases label (form (c i) (l i) b) (t i) a <;> rfl
  exact (((g 0).add (g 1)).add (g 2)).add ht.delta

theorem Block.pay (ht : Block x t) (hv : PN x v) (hl : Index x l) (b : Bool) (a : Person) :
    PZ x (fun i => UniformPair.pay (form (c i) (l i) b) (t i) a) := by
  refine ((ht.labelCost hv hl b a).pay ht.price (PZ.const x 3)).change ?_
  intro i
  unfold UniformPair.pay
  cases label (form (c i) (l i) b) (t i) a <;> simp only [getPay,amount,Nat.cast_ofNat]

theorem Block.payHigh (ht : Block x t) (hv : PN x v) (hl : Index x l) (b : Bool) (a : Person) :
    PZ x (fun i => UniformHigh.pay (form (c i) (l i) b) (t i) a) := by
  refine ((ht.labelCost hv hl b a).pay ht.high (ht.branch 14 7)).change ?_
  intro i
  unfold UniformHigh.pay
  cases label (form (c i) (l i) b) (t i) a <;> simp only [getPay,amount,Nat.cast_ofNat]
end
end Equilibrium.Complexity.Uniform
