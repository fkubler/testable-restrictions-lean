import Equilibrium.Membership

/-!
# An arithmetic program for each LP field

The program has no access to the data while constructing its instructions.
Its raw inputs are the prices, supplies, observed incomes and weights. One
instruction reads a guess bit and selects a difference of two atoms.
Even the two arms of the instruction are independent of the numerical input.
-/
namespace Equilibrium.Certificates.Fields
noncomputable section
open scoped Classical
variable {H T S R V : Type}

structure Data (H T S : Type) where
  p : T → S → ℚ
  w : T → S → ℚ
  m : H → T → ℚ
  π : T → S → ℚ

inductive Atom (H T S : Type)
  | zero | one
  | price (t : T) (i : S)
  | supply (t : T) (i : S)
  | income (h : H) (t : T)
  | ratio (t : T) (i : S)

def Atom.value (x : Data H T S) : Atom H T S → ℚ
  | .zero => 0
  | .one => 1
  | .price t i => x.p t i
  | .supply t i => x.w t i
  | .income h t => x.m h t
  | .ratio t i => x.p t i / x.π t i

/-- Number of rational input reads and arithmetic operations. -/
def Atom.cost : Atom H T S → ℕ
  | .zero | .one => 0
  | .price .. | .supply .. | .income .. => 1
  | .ratio .. => 3

abbrev FormCode (H T S : Type) := Option (Var H T S) → Atom H T S
structure Rule (H T S : Type) where
  left : FormCode H T S
  mode : Mode
  right : FormCode H T S

def Rule.eval (x : Data H T S) (r : Rule H T S) : Row (Var H T S) :=
  ⟨⟨fun i => (r.left i).value x⟩,r.mode,⟨fun i => (r.right i).value x⟩⟩

def cst (a : Atom H T S) : FormCode H T S
  | none => a
  | some _ => .zero

def unit (j : Var H T S) (a : Atom H T S) : FormCode H T S :=
  fun i => if i = some j then a else .zero

def spend (h : H) (t r : T) : FormCode H T S
  | some (.inl (a,u,i)) => if a = h then if u = r then .price t i else .zero else .zero
  | _ => .zero

def total (t : T) (i : S) : FormCode H T S
  | some (.inl (_,r,j)) => if r = t then if j = i then .one else .zero else .zero
  | _ => .zero

def base (observed : Bool) : BaseRows H T S → Rule H T S
  | .inl a => ⟨cst .zero,.weak,unit (.inl a) .one⟩
  | .inr (.inl (t,i)) => ⟨total t i,.equal,cst (.supply t i)⟩
  | .inr (.inr (h,t)) => if observed then ⟨spend h t t,.equal,cst (.income h t)⟩
      else ⟨cst .zero,.equal,cst .zero⟩

def gen : GeneralRows H T S → Bool → Rule H T S
  | .inl r, _ => base true r
  | .inr (h,t,r,k), false => ⟨cst (.income h t), if k then .weak else .strict,spend h t r⟩
  | .inr (h,t,r,k), true =>
      ⟨unit (.inr (h,r)) .one,if k then .strict else .weak,unit (.inr (h,t)) .one⟩

def sep (observed eu strict : Bool) : SepRows H T S → Bool → Rule H T S
  | .inl r, _ => base observed r
  | .inr (.inl a), _ => ⟨cst .zero,.strict,unit (.inr a) .one⟩
  | .inr (.inr (h,t,i,r,j)), false =>
      ⟨unit (.inl (h,t,i)) .one,.weak,unit (.inl (h,r,j)) .one⟩
  | .inr (.inr (h,t,i,r,j)), true =>
    if eu = true ∨ i = j then
      ⟨unit (.inr (h,t)) (.ratio t i),if strict then .strict else .weak,
        unit (.inr (h,r)) (.ratio r j)⟩
    else ⟨cst .zero,.equal,cst .zero⟩

variable (x : Data H T S)
def eval (x : Data H T S) (a : FormCode H T S) : Form (Var H T S) :=
  ⟨fun i => (a i).value x⟩

theorem cst_eval (a : Atom H T S) : eval x (cst a) = const (a.value x) := by
  unfold eval const
  congr 1
  funext i
  cases i <;> rfl

theorem unit_eval (j : Var H T S) (a : Atom H T S) :
    eval x (unit j a) = single j (a.value x) := by
  unfold eval single unit
  congr 1
  funext i
  split <;> rfl

theorem spend_eval (h : H) (t r : T) : eval x (spend h t r) = bill x.p h t r := by
  unfold eval bill
  congr 1
  funext i
  rcases i with _|⟨a,u,i⟩|b
  · rfl
  · simp only [spend]
    split_ifs <;> rfl
  · rfl

theorem total_eval (t : T) (i : S) : eval (H := H) x (total t i) = aggregate t i := by
  unfold eval aggregate
  congr 1
  funext z
  rcases z with _|⟨a,u,j⟩|b
  · rfl
  · simp only [total]
    split_ifs <;> rfl
  · rfl

theorem rule_eval (l r : FormCode H T S) (m : Mode) :
    Rule.eval x ⟨l,m,r⟩ = ⟨eval x l,m,eval x r⟩ := rfl

theorem base_eval (o : Bool) (r : BaseRows H T S) :
    Rule.eval x (base o r) = baseTable x.p x.w (if o then some x.m else none) r := by
  rcases r with a|⟨t,i⟩|⟨h,t⟩ <;> cases o <;>
    simp [base,baseTable,rule_eval,unit_eval,total_eval,spend_eval,cst_eval,Atom.value]

theorem gen_eval (r : GeneralRows H T S) (b : Bool) :
    Rule.eval x (gen r b) = generalTable x.p x.w x.m r b := by
  rcases r with r|⟨h,t,u,k⟩
  · exact base_eval x true r
  · cases b <;> cases k <;>
      simp [gen,generalTable,rule_eval,unit_eval,spend_eval,cst_eval,Atom.value]

theorem sep_eval (o eu strict : Bool) (r : SepRows H T S) (b : Bool) :
    Rule.eval x (sep o eu strict r b) =
      sepTable x.p x.w (if o then some x.m else none) x.π eu strict r b := by
  rcases r with r|a|⟨h,t,i,u,j⟩
  · exact base_eval x o r
  · simp [sep,sepTable,rule_eval,unit_eval,cst_eval,Atom.value]
  · cases b <;> by_cases q : eu = true ∨ i = j <;>
      simp only [sep,sepTable,q,if_true,if_false,rule_eval,unit_eval,cst_eval,Atom.value]


abbrev Arms (H T S : Type) := Atom H T S × Atom H T S
abbrev Col (H T S : Type) := Option (Option (Var H T S))

def arms (r : Rule H T S) (reverse : Bool) : Col H T S → Arms H T S
  | none => (if r.mode = .strict then .one else .zero,.zero)
  | some j => if r.mode = .equal ∧ reverse = true then (r.left j,r.right j)
              else (r.right j,r.left j)

def diff (x : Data H T S) (p : Arms H T S) := p.1.value x - p.2.value x

def code (A : R → Bool → Rule H T S) (b : R → Bool) :
    Option (R × Bool) → Col H T S → Arms H T S
  | none, some (some _) => (.zero,.zero)
  | none, _ => (.one,.zero)
  | some (r,k), j => arms (A r (b r)) k j

def matrix (x : Data H T S) (A : R → Bool → Rule H T S) (b : R → Bool) :
    LP (Option (R × Bool)) (Option (Var H T S)) where
  A := fun i j => diff x (code A b i (some j))
  b := fun i => diff x (code A b i none)

theorem exact_matrix (A : R → Bool → Rule H T S) (b : R → Bool) :
    matrix x A b = compile (fun r k => Rule.eval x (A r k)) b := by
  unfold matrix compile
  congr 1
  · funext i j
    rcases i with _|⟨r,k⟩
    · cases j <;> simp [diff,code,Atom.value]
    · simp only [code,arms,Row.diff,Row.reverse,Rule.eval]
      split <;> rfl
  · funext i
    rcases i with _|⟨r,k⟩
    · simp [diff,code,Atom.value]
    · simp only [code,arms,diff,Row.rhs,Rule.eval]
      split <;> simp [Atom.value]

theorem general_matrix (b : GeneralRows H T S → Bool) :
    matrix x gen b = compile (generalTable x.p x.w x.m) b := by
  rw [exact_matrix]
  simp only [gen_eval]

theorem separable_matrix (o eu strict : Bool) (b : SepRows H T S → Bool) :
    matrix x (sep o eu strict) b =
      compile (sepTable x.p x.w (if o then some x.m else none) x.π eu strict) b := by
  rw [exact_matrix]
  simp only [sep_eval]

/-- One selector read, two operands, one subtraction, one output write.
This counts evaluation of an indexed arithmetic instruction. -/
def cost (p : Arms H T S) := 1 + p.1.cost + p.2.cost + 1 + 1

theorem cost_bound (p : Arms H T S) : cost p ≤ 9 := by
  have one (a : Atom H T S) : a.cost ≤ 3 := by cases a <;> simp [Atom.cost]
  unfold cost
  have := one p.1
  have := one p.2
  omega

open Fintype
variable [Fintype R] [Fintype H] [Fintype T] [Fintype S]
def work (A : R → Bool → Rule H T S) (b : R → Bool) :=
  ∑ i : Option (R × Bool), ∑ j : Col H T S, cost (code A b i j)

theorem work_bound (A : R → Bool → Rule H T S) (b : R → Bool) :
    work A b ≤ (card R*2+1)*((card (Var H T S)+2)*9) := by
  refine le_trans (b := ∑ _i : Option (R × Bool), ∑ _j : Col H T S, 9)
    (Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ => cost_bound _))) ?_
  simp [Col,card_option,card_prod,Nat.add_assoc]

end
end Equilibrium.Certificates.Fields
