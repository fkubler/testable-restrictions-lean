import Equilibrium.Reductions

/-!
# Appendix K. The three-good economy

We use the first spending table of the paper. Two different multiplier
bonuses suffice at occurrences. The other dates all use the same bonus.
The price premium is fixed at 1 percent. This avoids dependence on the
size of the instance at the expense of permitting kinks in utility.
All quantity and slope comparisons apply across physical goods.

Positions a, b and c at a date refer to its own group and its two targets
(or spare). A permutation changes them to the three physical goods.
-/

namespace Equilibrium.Reductions.K
open CommonBeliefs Node
noncomputable section

variable {X C : Type} {F : C → Pos → X} {v : X → Bool}

inductive Sector (X C : Type) where
  | u (i : C) (j : Pos)
  | auxU (x : X) (s : Aux)
  | e (x : X) (p : Pair)
  | g (x : X) (p : Pair)
  | spare (x : X) (p : Pair)

def sector (F : C → Pos → X) : Node X C → Pos → Sector X C
  | occ i j, .a => .u i j
  | occ i j, .b => .e (F i j) (slot j)
  | occ i j, .c => .u i j.next
  | aux x s, .a => .auxU x s
  | aux x s, .b => .e x s.src
  | aux x s, .c => .auxU x s.rev
  | partner i j, .a => .e (F i j) (slot j)
  | partner i j, .b => .g (F i j) (slot j)
  | partner i j, .c => .u i j
  | mate x s, .a => .e x s.src
  | mate x s, .b => .g x s.src
  | mate x s, .c => .auxU x s
  | bridge x s, .a => .e x s.src
  | bridge x s, .b => .g x s.src
  | bridge x s, .c => .e x s.rev.src
  | anchor x p, .a => .g x p
  | anchor x p, .b => .e x p
  | anchor x p, .c => .spare x p

def good : Sector X C → Pos
  | .u _ j => j
  | .auxU _ s => (goods s.src).2.2
  | .e _ p => (goods p).1
  | .g _ p => (goods p).2.1
  | .spare _ p => (goods p).2.2

private theorem perm (F : C → Pos → X) (t : Node X C) :
    Function.Bijective (fun i => good (sector F t i)) := by
  apply Finite.injective_iff_bijective.mp
  intro i j e
  cases t with
  | occ _ k | partner _ k => cases k <;> cases i <;> cases j <;> first | rfl | contradiction
  | bridge _ s => cases s <;> cases i <;> cases j <;> first | rfl | contradiction
  | anchor _ p => cases p <;> cases i <;> cases j <;> first | rfl | contradiction
  | aux _ s | mate _ s => cases s <;> cases i <;> cases j <;> first | rfl | contradiction

def physical (F : C → Pos → X) (t : Node X C) : Pos ≃ Pos :=
  Equiv.ofBijective _ (perm F t)

theorem targeting {s t} (e : Edge F s t) :
    ∃ j, j ≠ Pos.a ∧ sector F s j = sector F t .a := by
  have E {a x p} (h : group F a = some (x,p)) :
      sector F a .a = .e x p ∧ sector F a .b = .g x p := by
    cases a <;> simp [group] at h <;> obtain ⟨rfl,rfl⟩ := h <;> exact ⟨rfl,rfl⟩
  cases e with
  | toAnchor _ _ _ h => exact ⟨.b,by decide,(E h).2⟩
  | fromAnchor _ _ _ h | toE _ _ _ h | auxToE _ _ _ h =>
    exact ⟨.b,by decide,(E h).1.symm⟩
  | cross _ _ _ h => exact ⟨.c,by decide,(E h).1.symm⟩
  | _ => exact ⟨.c,by decide,rfl⟩

inductive Row where
  | o | m | b | a
  deriving DecidableEq

def row : Node X C → Row
  | occ _ _ | aux _ _ => .o
  | partner _ _ | mate _ _ => .m
  | bridge _ _ => .b
  | anchor _ _ => .a

inductive Class where
  | u | e | g | spare
  deriving DecidableEq

def kind : Sector X C → Class
  | .u _ _ | .auxU _ _ => .u
  | .e _ _ => .e
  | .g _ _ => .g
  | .spare _ _ => .spare

def use : Row → Pos → Class
  | .o, .a | .o, .c | .m, .c => .u
  | .o, .b | .m, .a | .b, .a | .b, .c | .a, .b => .e
  | .m, .b | .b, .b | .a, .a => .g
  | .a, .c => .spare

theorem kind_use (F : C → Pos → X) (t : Node X C) (i : Pos) :
    kind (sector F t i) = use (row t) i := by cases t <;> cases i <;> rfl

/-- Twice the spending of the date's color (true) or other consumer (false). -/
def pay : Row → Pos → Bool → ℕ
  | .o, .a, b => if b then 20 else 2
  | .o, .b, b => if b then 11 else 29
  | .o, .c, _ => 4
  | .m, .a, b | .b, .a, b => if b then 82 else 2
  | .m, .b, b | .b, .b, b => if b then 40 else 120
  | .m, .c, _ => 4
  | .b, .c, _ | .a, .b, _ => 20
  | .a, .a, b => if b then 402 else 2
  | .a, .c, b => if b then 200 else 600

def income : Row → ℝ
  | .o => 17.5
  | .m => 63
  | .b => 71
  | .a => 311

def total : Class → Pos → ℝ
  | .u, .a => 11
  | .u, _ => 4
  | .e, .a => 42
  | .e, _ => 20
  | .g, .a => 202
  | .g, _ => 80
  | .spare, _ => 400

/-- Twenty times the multiplier before the income normalization. -/
def mu (r : Row) (b heavy : Bool) : ℕ :=
  let y := if r = .o then if heavy then 2 else 1 else 6
  if b then 30-y else 30+y

def mark (i : Pos) : ℝ := if i = .a then 1.01 else 1

/-- Units of 1/(202 P) and P/2000, respectively. -/
def qty (r : Row) (i : Pos) (b : Bool) := pay r i b * (if i = .a then 100 else 101)
def sl (r : Row) (i : Pos) (b h : Bool) := mu r b h * (if i = .a then 101 else 100)

theorem spend (r : Row) (i : Pos) (b : Bool) :
    mark i * (qty r i b : ℝ) / 202 = (pay r i b : ℝ)/2 := by
  unfold mark qty
  split <;> push_cast <;> ring

theorem income_pos (r : Row) : 0 < income r := by cases r <;> norm_num [income]

theorem totals (r : Row) (i : Pos) :
    (pay r i true : ℝ)/2 + (pay r i false : ℝ)/2 = total (use r i) i := by
  cases r <;> cases i <;> norm_num [pay,total,use]

theorem budget (r : Row) (b : Bool) :
    ∑ i, (pay r i b : ℝ)/2 = income r := by
  rw [show (Finset.univ : Finset Pos) = {.a,.b,.c} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  cases r <;> cases b <;> norm_num [pay,income]


def groupColor (F : C → Pos → X) (v : X → Bool) : Sector X C → Bool
  | .u i j => v (F i j)
  | .auxU x s => base (v x) s.src
  | .e x p => !(base (v x) p)
  | .g x p | .spare x p => base (v x) p

def high (F : C → Pos → X) (v : X → Bool) : Sector X C → Bool
  | .u i j => decide (v (F i j.next.next) = v (F i j))
  | _ => false

def flag (F : C → Pos → X) (v : X → Bool) (t : Node X C) :=
  high F v (sector F t .a)

def selected (F : C → Pos → X) (v : X → Bool) (h : Bool) (t : Node X C) :=
  decide (paint F v t = h)

/-- Restrictions on two selection flags. b,h refer to the current date
and c,k refer to the group whose good is purchased. -/
def Allowed (r : Row) (i : Pos) (b h c k : Bool) : Prop :=
  if i = .a then b = c ∧ h = k
  else if i = .c ∧ r = .o then b = c → h = false ∧ k = true
  else if i = .c ∧ r = .a then b = c
  else b ≠ c

theorem allowed (hv : Satisfies F v) (t : Node X C) (i : Pos) (h : Bool) :
    Allowed (row t) i (selected F v h t) (flag F v t)
      (decide (groupColor F v (sector F t i) = h)) (high F v (sector F t i)) := by
  have same {a b : Bool} (e : decide (a = h) = decide (b = h)) : a = b := by
    cases a <;> cases b <;> cases h <;> simp_all
  cases t with
  | occ k j =>
    cases i
    · exact ⟨rfl,rfl⟩
    · cases e : v (F k j) <;> cases h <;> simp [Allowed,row,selected,paint,sector,groupColor,base_slot,e]
    · have good := hv k
      simp only [Allowed,row,selected,paint,sector,groupColor,high,flag,if_true,
        and_self, reduceCtorEq, if_false]
      intro e
      have eq := same e
      simp only [decide_eq_false_iff_not,decide_eq_true_eq]
      unfold NAE at good
      cases j <;> simp only [Pos.next] at eq ⊢ <;>
        cases e₁ : v (F k .a) <;> cases e₂ : v (F k .b) <;> cases e₃ : v (F k .c) <;>
        simp [e₁,e₂,e₃] at good eq ⊢
  | bridge x s =>
    cases s <;> cases i <;> cases e : v x <;> cases h <;>
      simp [Allowed,row,selected,paint,sector,groupColor,high,flag,Bridge.src,Bridge.rev,base,e]
  | aux x s =>
    cases s <;> cases i <;> cases e : v x <;> cases h <;>
      simp [Allowed,row,selected,paint,sector,groupColor,high,flag,Aux.src,Aux.rev,base,e]
  | partner k j =>
    cases i <;> cases e : v (F k j) <;> cases h <;>
      simp [Allowed,row,selected,paint,sector,groupColor,high,flag,base_slot,e]
  | mate x s =>
    cases i <;> cases e : base (v x) s.src <;> cases h <;>
      simp [Allowed,row,selected,paint,sector,groupColor,high,flag,e]
  | anchor x p =>
    cases i <;> cases e : base (v x) p <;> cases h <;>
      simp [Allowed,row,selected,paint,sector,groupColor,high,flag,e]


/-- Each row gives the ordered quantity and slope pairs for one agent
within a group. A heavier occurrence can face a lower multiplier at the
preceding occurrence than a lighter one can. -/
def Curve : Class → Bool → Bool → ℕ → ℕ → Prop
  | .u, true, true, x, l => (x = 2000 ∧ l = 2828) ∨ (x = 404 ∧ 2900 ≤ l)
  | .u, true, false, x, l => (x = 2000 ∧ l = 2929) ∨ (x = 404 ∧ 3100 ≤ l)
  | .u, false, _, x, l => (x = 200 ∧ 3131 ≤ l) ∨ (x = 404 ∧ l ≤ 3100)
  | .e, true, _, x, l => (x = 8200 ∧ l = 2424) ∨
      (x = 2929 ∧ 3100 ≤ l ∧ l ≤ 3200) ∨ (x = 2020 ∧ l = 3600)
  | .e, false, _, x, l => (x = 200 ∧ l = 3636) ∨
      (x = 1111 ∧ 2800 ≤ l ∧ l ≤ 2900) ∨ (x = 2020 ∧ l = 2400)
  | .g, true, _, x, l => (x = 40200 ∧ l = 2424) ∨ (x = 12120 ∧ l = 3600)
  | .g, false, _, x, l => (x = 200 ∧ l = 3636) ∨ (x = 4040 ∧ l = 2400)
  | .spare, true, _, x, _ => x = 20200
  | .spare, false, _, x, _ => x = 60600

theorem curve_order {k c d x y a b} (hx : Curve k c d x a)
    (hy : Curve k c d y b) (lt : x < y) : b < a := by
  cases k <;> cases c <;> cases d <;> simp only [Curve] at hx hy <;> omega

set_option maxHeartbeats 1500000 in
theorem fits (r : Row) (i : Pos) (b h c k : Bool) (a : Allowed r i b h c k) :
    Curve (use r i) c k (qty r i b) (sl r i b h) := by
  cases r <;> cases i <;> cases b <;> cases h <;> cases c <;> cases k <;>
    simp [Allowed] at a <;> simp [Curve,use,qty,sl,pay,mu]

theorem ranges (r : Row) (i : Pos) (b h : Bool) :
    200 ≤ qty r i b ∧ qty r i b ≤ 60600 ∧ 2400 ≤ sl r i b h ∧ sl r i b h ≤ 3636 := by
  cases r <;> cases i <;> cases b <;> cases h <;> decide


abbrev Scale (X C : Type) := Sector X C → ℝ

def separated (P : Scale X C) :=
  ∀ g k, g ≠ k → 1000*P g ≤ P k ∨ 1000*P k ≤ P g

def priceAt (F : C → Pos → X) (P : Scale X C) (t : Node X C) (i : Pos) :=
  mark i * P (sector F t i) / income (row t)

def supplyAt (F : C → Pos → X) (P : Scale X C) (t : Node X C) (i : Pos) :=
  total (kind (sector F t i)) i / (mark i * P (sector F t i))

def price (F : C → Pos → X) (P : Scale X C) (t : Node X C) (i : Pos) :=
  priceAt F P t ((physical F t).symm i)

def supply (F : C → Pos → X) (P : Scale X C) (t : Node X C) (i : Pos) :=
  supplyAt F P t ((physical F t).symm i)

def units (F : C → Pos → X) (v : X → Bool) (h : Bool) (t : Node X C) (i : Pos) :=
  qty (row t) i (selected F v h t)

def slopes (F : C → Pos → X) (v : X → Bool) (h : Bool) (t : Node X C) (i : Pos) :=
  sl (row t) i (selected F v h t) (flag F v t)

def amount (F : C → Pos → X) (P : Scale X C) (v : X → Bool) (h : Bool) (t : Node X C) (i : Pos) :=
  (units F v h t i : ℝ) / (202 * P (sector F t i))

def bundle (F : C → Pos → X) (P : Scale X C) (v : X → Bool) (h : Bool) (t : Node X C) (i : Pos) :=
  amount F P v h t ((physical F t).symm i)

theorem mark_pos (i) : 0 < mark i := by unfold mark; split <;> norm_num

variable {P : Scale X C}

theorem price_pos (hp : ∀ g, 0 < P g) (t i) : 0 < price F P t i :=
  div_pos (mul_pos (mark_pos _) (hp _)) (income_pos _)

theorem bounds (v : X → Bool) (h t i) :
    (200 ≤ (units F v h t i : ℝ) ∧ (units F v h t i : ℝ) ≤ 60600) ∧
    (2400 ≤ (slopes F v h t i : ℝ) ∧ (slopes F v h t i : ℝ) ≤ 3636) := by
  obtain ⟨a,b,c,d⟩ := ranges (row t) i (selected F v h t) (flag F v t)
  unfold units slopes
  exact_mod_cast And.intro (And.intro a b) (And.intro c d)

theorem positive (hp : ∀ g, 0 < P g) (v : X → Bool) (h t i) : 0 < bundle F P v h t i := by
  apply div_pos _ (mul_pos (by norm_num) (hp _))
  exact lt_of_lt_of_le (by norm_num) (bounds v _ _ _).1.1

theorem charge (hp : ∀ g, 0 < P g) (v : X → Bool) (h t i) :
    mark i * P (sector F t i) * amount F P v h t i = (pay (row t) i (selected F v h t) : ℝ)/2 := by
  unfold amount units
  rw [← spend]
  have hP := (hp (sector F t i)).ne'
  field_simp
  ring

theorem clears (hp : ∀ g, 0 < P g) (v : X → Bool) (t i) :
    ∑ h : Bool, bundle F P v h t i = supply F P t i := by
  let j := (physical F t).symm i
  rw [show (Finset.univ : Finset Bool) = {true,false} by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton]
  change amount F P v true t j + amount F P v false t j = supplyAt F P t j
  unfold supplyAt
  rw [eq_div_iff (mul_pos (mark_pos _) (hp _)).ne', mul_comm, mul_add,
    charge hp,charge hp,kind_use]
  unfold selected
  cases e : paint F v t
  · rw [add_comm]; exact totals _ _
  · exact totals _ _

theorem exhaust (hp : ∀ g, 0 < P g) (v : X → Bool) (h t) :
    ∑ i, price F P t i * bundle F P v h t i = 1 := by
  rw [← Equiv.sum_comp (physical F t)]
  simp only [price,bundle,Equiv.symm_apply_apply,priceAt,div_mul_eq_mul_div,charge hp]
  rw [← Finset.sum_div,budget,div_self (income_pos _).ne']


def index (α : ℝ) (F : C → Pos → X) (v : X → Bool) (h : Bool) (t : Node X C) :=
  (mu (row t) (selected F v h t) (flag F v t) : ℝ) * income (row t) * α / 20

theorem index_pos {α : ℝ} (ha : 0 < α) (v : X → Bool) (h t) :
    0 < index α F v h t := by
  have pos (r b d) : 0 < (mu r b d : ℝ) := by
    have hn : 0 < mu r b d := by cases r <;> cases b <;> cases d <;> decide
    exact_mod_cast hn
  exact div_pos (mul_pos (mul_pos (pos _ _ _) (income_pos _)) ha) (by norm_num)

def scaled (F : C → Pos → X) (P : Scale X C) (v : X → Bool) (h : Bool) (t : Node X C) (i : Pos) :=
  (slopes F v h t i : ℝ) * P (sector F t i) / 2000

theorem slope_eq {α : ℝ} (ha : 0 < α) (v : X → Bool) (h t i) :
    index α F v h t * (priceAt F P t i / α) = scaled F P v h t i := by
  have hn := (income_pos (row t)).ne'
  unfold index priceAt scaled slopes sl mark
  split <;> push_cast <;> field_simp <;> ring

theorem at_curve (hv : Satisfies F v) (h t i) :
    Curve (kind (sector F t i)) (decide (groupColor F v (sector F t i) = h))
      (high F v (sector F t i)) (units F v h t i) (slopes F v h t i) := by
  rw [kind_use]
  exact fits _ _ _ _ _ _ (allowed hv t i h)

/-- The base-price separation dominates the full spread of expenditures. -/
theorem apart (hp : ∀ g, 0 < P g) (v : X → Bool) (h : Bool) {t i s j}
    (le : 1000 * P (sector F t i) ≤ P (sector F s j)) :
    amount F P v h s j < amount F P v h t i ∧ scaled F P v h t i < scaled F P v h s j := by
  obtain ⟨⟨qt,_⟩,⟨_,lt⟩⟩ := bounds (F := F) v h t i
  obtain ⟨⟨_,qs⟩,⟨ls,_⟩⟩ := bounds (F := F) v h s j
  have pt := hp (sector F t i)
  have ps := hp (sector F s j)
  constructor
  · unfold amount
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right qt ps.le,mul_le_mul_of_nonneg_right qs pt.le]
  · unfold scaled
    apply div_lt_div_of_pos_right _ (by norm_num)
    linarith [mul_le_mul_of_nonneg_right lt pt.le,mul_le_mul_of_nonneg_right ls ps.le]

theorem fall (hp : ∀ g, 0 < P g) (sep : separated P) (hv : Satisfies F v)
    (h t i s j) (gt : amount F P v h s j < amount F P v h t i) :
      scaled F P v h t i < scaled F P v h s j := by
    by_cases eq : sector F t i = sector F s j
    · have h₁ := at_curve hv h t i
      have h₂ := at_curve hv h s j
      rw [eq] at h₁
      unfold amount at gt
      rw [eq,div_lt_div_iff_of_pos_right (mul_pos (by norm_num) (hp _))] at gt
      have lt := curve_order h₂ h₁ (by exact_mod_cast gt)
      unfold scaled
      rw [eq]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast lt) (hp _))
        (by norm_num)
    rcases sep _ _ eq with le|le
    · exact (apart hp v h le).2
    · exact (lt_asymm gt (apart hp v h le).1).elim

theorem supported {α : ℝ} (ha : 0 < α) (hp : ∀ g, 0 < P g) (sep : separated P)
    (hv : Satisfies F v) (h) :
    Supported (fun t i => price F P t i / α) (bundle F P v h) := by
  refine ⟨index α F v h, index_pos ha v h, ?_⟩
  intro t i s j gt
  simp only [price,slope_eq ha]
  exact fall hp sep hv h _ _ _ _ gt


/-- Income is one at each date. Set common to True to require the same
index across all states, and strict to True to require strict concavity.
The positive constant weight α can be 1 (additivity) or 1/3 (EU). -/
def Accept (F : C → Pos → X) (P : Scale X C) (α : ℝ) (common strict : Prop) :=
  ∃ x : Bool → Node X C → Pos → ℝ,
    (∀ h t i, 0 ≤ x h t i) ∧ (∀ t i, ∑ h, x h t i = supply F P t i) ∧
    (∀ h t, ∑ i, price F P t i * x h t i = 1) ∧
    ∀ h, ∃ u : Pos → ℝ → ℝ, (∀ i, IncreasingConcave (u i)) ∧
      (strict → ∀ i, Bernoulli (u i)) ∧ (common → ∀ i j, u i = u j) ∧
      ∀ t, Optimal (price F P t) (fun _ => α) (x h t) u

variable {α : ℝ} {common strict : Prop}

/-- K.3 without the differentiability refinement. The same allocation
works for both models, including all cross-good comparisons. -/
theorem accept [Fintype (Node X C)] (ha : 0 < α) (hp : ∀ g, 0 < P g) (sep : separated P)
    (hv : Satisfies F v) : Accept F P α common strict := by
  refine ⟨bundle F P v,fun h t i => (positive hp v h t i).le,clears hp v,exhaust hp v,?_⟩
  intro h
  obtain ⟨u,hu,ho⟩ := eu_suff (price_pos (F := F) hp) (fun _ _ => ha)
    (fun t i => (positive hp v h t i).le) (supported ha hp sep hv h)
  exact ⟨fun _ => u,fun _ => ⟨hu.1,hu.2.1,hu.2.2.concaveOn⟩,fun _ _ => hu,
    fun _ _ _ => rfl,ho⟩

def cls : Node X C → Kind
  | occ _ _ | aux _ _ => .occurrence
  | mate _ _ | partner _ _ | bridge _ _ => .eGroup
  | anchor _ _ => .gGroup

theorem own_cls (t : Node X C) : total (kind (sector F t .a)) .a = ownBudget (cls t) := by
  cases t <;> rfl

theorem targeted_cls (t : Node X C) {j : Pos} (hj : j ≠ .a) :
    total (kind (sector F t .a)) j = targetBudget (cls t) := by
  cases j <;> cases t <;> first | rfl | contradiction

theorem coordinate_eq {s t : Node X C} {j : Pos} (e : sector F s j = sector F t .a) :
    physical F s j = physical F t .a :=
  congrArg good e

theorem offer (s t : Node X C) (e : Edge F s t) :
    price F P s (physical F t .a) = P (sector F t .a) / income (row s) ∧
    supply F P s (physical F t .a) = targetBudget (cls t) / P (sector F t .a) := by
  obtain ⟨j,hj,eq⟩ := targeting e
  rw [← coordinate_eq eq]
  simp only [price,supply,Equiv.symm_apply_apply,priceAt,supplyAt,eq,mark,if_neg hj,
    one_mul,targeted_cls t hj,and_self]

theorem unscale {p m n a b : ℝ} (ha : 0 < α) (ha' : 0 < a) (hb : 0 < b)
    (e : n * (1.01*p/b/α) ≤ m * (p/a/α)) :
    n/b * ((1+1/100)*p) ≤ m/a * p := by
  calc
    _ = n * (1.01*p/b/α) * α := by field_simp; ring
    _ ≤ m * (p/a/α) * α := mul_le_mul_of_nonneg_right e ha.le
    _ = _ := by field_simp; ring

/-- K.2 applied to an arbitrary rationalizing allocation. In particular,
strict concavity and a common index are unnecessary in this direction. -/
theorem recover [Fintype (Node X C)] (ha : 0 < α) (hp : ∀ g, 0 < P g) (rat : Accept F P α common strict) :
    Satisfiable F := by
  obtain ⟨x,hx,clear,_,hu⟩ := rat
  have hμ (h) : ∃ μ : Node X C → ℝ, (∀ t, 0 < μ t) ∧ ∀ t i s, x h s i < x h t i →
      μ t * (price F P t i / α) ≤ μ s * (price F P s i / α) := by
    obtain ⟨u,inc,_,_,ho⟩ := hu h
    exact (lemma1_additive_weak (price_pos hp) (fun _ _ => ha) (hx h)).mpr ⟨u,inc,ho⟩
  choose μ pos rule using hμ
  have cap (t i) : x true t i + x false t i = supply F P t i := by
    have e := clear t i
    rw [show (Finset.univ : Finset Bool) = {true,false} by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton] at e
    exact e
  apply extract cls (fun t => P (sector F t .a)) (1/100)
    (fun h t => x h t (physical F t .a)) (fun h t => μ h t / income (row t))
    (fun h s t => x h s (physical F t .a)) (fun _ => hp _) (by norm_num) le_rfl
    (fun h t => div_pos (pos _ _) (income_pos _))
  · intro t
    rw [cap]
    simp only [supply,Equiv.symm_apply_apply,supplyAt,own_cls,mark,if_true]
    have hn : 0 < 1.01 * P (sector F t .a) := mul_pos (by norm_num) (hp _)
    rw [show (1:ℝ)+1/100 = 1.01 by norm_num,mul_div_cancel₀ _ hn.ne']
    linarith
  · intro h s t e
    have hi : x h s (physical F t .a) ≤ supply F P s (physical F t .a) := by
      rw [← cap]
      cases h
      · exact le_add_of_nonneg_left (hx _ _ _)
      · exact le_add_of_nonneg_right (hx _ _ _)
    rw [(offer s t e).2] at hi
    have le := (le_div_iff₀ (hp _)).mp hi
    linarith
  · intro h s t e lt
    have cmp := rule h t (physical F t .a) s lt
    rw [(offer s t e).1] at cmp
    have own : price F P t (physical F t .a) =
        1.01 * P (sector F t .a) / income (row t) := by
      simp only [price,Equiv.symm_apply_apply,priceAt,mark,if_true]
    rw [own] at cmp
    exact unscale ha (income_pos _) (income_pos _) cmp

theorem economy_iff [Fintype (Node X C)] (ha : 0 < α) (hp : ∀ g, 0 < P g) (sep : separated P) :
    Accept F P α common strict ↔ Satisfiable F := by
  constructor
  · exact recover ha hp
  · rintro ⟨v,hv⟩
    exact accept ha hp sep hv


instance : Fintype Pair where
  elems := {.m1,.m2,.m3,.m4,.m5}
  complete := by intro i; cases i <;> simp

instance : Fintype Bridge where
  elems := {.b12,.b21,.b34,.b43}
  complete := by intro i; cases i <;> simp

instance : Fintype Aux where
  elems := {.u23,.u32,.u45,.u54}
  complete := by intro i; cases i <;> simp

abbrev NodeCode (X C : Type) :=
  X × (Pair ⊕ Bridge ⊕ (Aux × Bool)) ⊕ (C × Pos × Bool)

def fromCode : NodeCode X C → Node X C
  | .inl (x,.inl p) => anchor x p
  | .inl (x,.inr (.inl s)) => bridge x s
  | .inl (x,.inr (.inr (s,false))) => aux x s
  | .inl (x,.inr (.inr (s,true))) => mate x s
  | .inr (i,j,false) => occ i j
  | .inr (i,j,true) => partner i j

theorem covers : Function.Surjective (fromCode (X := X) (C := C)) := by
  intro t
  cases t with
  | anchor x p => exact ⟨.inl (x,.inl p),rfl⟩
  | bridge x s => exact ⟨.inl (x,.inr (.inl s)),rfl⟩
  | aux x s => exact ⟨.inl (x,.inr (.inr (s,false))),rfl⟩
  | mate x s => exact ⟨.inl (x,.inr (.inr (s,true))),rfl⟩
  | occ i j => exact ⟨.inr (i,j,false),rfl⟩
  | partner i j => exact ⟨.inr (i,j,true),rfl⟩

abbrev SectorCode (X C : Type) :=
  (C × Pos) ⊕ X × (Aux ⊕ (Pair × Pos))

def nameSector : SectorCode X C → Sector X C
  | .inl (i,j) => .u i j
  | .inr (x,.inl s) => .auxU x s
  | .inr (x,.inr (p,.a)) => .e x p
  | .inr (x,.inr (p,.b)) => .g x p
  | .inr (x,.inr (p,.c)) => .spare x p

theorem named : Function.Surjective (nameSector (X := X) (C := C)) := by
  intro g
  cases g with
  | u i j => exact ⟨.inl (i,j),rfl⟩
  | auxU x s => exact ⟨.inr (x,.inl s),rfl⟩
  | e x p => exact ⟨.inr (x,.inr (p,.a)),rfl⟩
  | g x p => exact ⟨.inr (x,.inr (p,.b)),rfl⟩
  | spare x p => exact ⟨.inr (x,.inr (p,.c)),rfl⟩

instance [Fintype X] [Fintype C] : Fintype (Node X C) := by
  classical
  exact Fintype.ofSurjective fromCode covers

instance [Fintype X] [Fintype C] : Fintype (Sector X C) := by
  classical
  exact Fintype.ofSurjective nameSector named

def powers (r : Sector X C → ℕ) : Scale X C := fun g => 1000 ^ r g

theorem power_gap {r : Sector X C → ℕ} (inj : Function.Injective r) :
    separated (powers r) := by
  have step {a b} (lt : r a < r b) : 1000 * powers r a ≤ powers r b := by
    unfold powers
    rw [mul_comm, ← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) lt
  intro g k ne
  rcases Nat.lt_or_gt_of_ne (show r g ≠ r k from fun e => ne (inj e)) with h | h
  · exact .inl (step h)
  · exact .inr (step h)

variable [Fintype X] [Fintype C]

def rank (g : Sector X C) := (Fintype.equivFin _ g).val + 1

theorem rank_injective : Function.Injective (rank (X := X) (C := C)) := by
  intro a b eq
  apply (Fintype.equivFin _).injective
  apply Fin.ext
  exact Nat.succ.inj eq

theorem size :
    Fintype.card (Node X C) ≤ 17 * Fintype.card X + 6 * Fintype.card C ∧
    ∀ g : Sector X C, rank g ≤ 19 * Fintype.card X + 3 * Fintype.card C := by
  have pa : Fintype.card Pair = 5 := by decide
  have br : Fintype.card Bridge = 4 := by decide
  have au : Fintype.card Aux = 4 := by decide
  constructor
  · apply le_trans (Fintype.card_le_of_surjective fromCode covers)
    simp [NodeCode,Fintype.card_sum,Fintype.card_prod,pa,br,au,Reduction.pos_card]
    omega
  · intro g
    have le : rank g ≤ Fintype.card (Sector X C) := (Fintype.equivFin _ g).isLt
    apply le_trans (le.trans (Fintype.card_le_of_surjective nameSector named))
    simp [SectorCode,Fintype.card_sum,Fintype.card_prod,pa,au,Reduction.pos_card]
    omega

/-- Two agents, three goods, unit incomes. Both classes of preferences
give exactly the same answer on the constructed data, even when allowing
weak concavity in the negative direction. -/
theorem signed_to_three_goods (G : C → Pos → X × Bool) (ha : 0 < α) :
    Accept (Reduction.mono G) (powers rank) α common strict ↔ Selection.ThreeSAT G :=
  (economy_iff ha (fun _ => pow_pos (by norm_num) _) (power_gap rank_injective)).trans
    (Reduction.monotone_iff _)


end
end Equilibrium.Reductions.K

/-! ## Larger fixed populations and any number of extra goods

The two principal agents are indexed by Bool. Extra consumers and extra
goods are indexed by H and L respectively. All extra goods use one
large common price. Ties in consumption make this simplification possible.
Prices and incomes are normalized to unit wealth for the principal agents.
-/
namespace Equilibrium.Reductions.K.More
open CommonBeliefs
noncomputable section

variable {X C H L : Type} {F : C → Pos → X} {v : X → Bool} {P : Scale X C}
variable {α B : ℝ} {common strict : Prop}

def raw (F : C → Pos → X) (P : Scale X C) (B : ℝ) (t : Node X C) : Pos ⊕ L → ℝ
  | .inl i => price F P t i * income (row t)
  | .inr _ => B

def stock (F : C → Pos → X) (P : Scale X C) (B : ℝ) (t : Node X C) : Pos ⊕ L → ℝ
  | .inl i => supply F P t i
  | .inr _ => 40/B

def main (F : C → Pos → X) (P : Scale X C) (B : ℝ) (v : X → Bool) (h : Bool)
    (t : Node X C) : Pos ⊕ L → ℝ
  | .inl i => bundle F P v h t i
  | .inr _ => 20/B

theorem raw_pos (hp : ∀ g, 0 < P g) (hb : 0 < B) (t) (i : Pos ⊕ L) :
    0 < raw F P B t i := by
  cases i
  · exact mul_pos (price_pos hp _ _) (income_pos _)
  · exact hb

theorem far (hp : ∀ g, 0 < P g) (hb : 0 < B) (big : ∀ g, 1000*P g ≤ B)
    (v : X → Bool) (h t i s) :
    20/B < amount F P v h t i ∧
    scaled F P v h t i < (mu (row s) (selected F v h s) (flag F v s) : ℝ) * B / 20 := by
  have p := hp (sector F t i)
  have bound := big (sector F t i)
  obtain ⟨⟨q,_⟩,⟨_,l⟩⟩ := bounds (F := F) v h t i
  have mn (r b d) : 24 ≤ (mu r b d : ℝ) := by
    have tmp : 24 ≤ mu r b d := by cases r <;> cases b <;> cases d <;> decide
    exact_mod_cast tmp
  constructor
  · unfold amount
    rw [div_lt_div_iff₀ hb (by positivity)]
    linarith [mul_le_mul_of_nonneg_right q hb.le]
  · unfold scaled
    linarith [mul_le_mul_of_nonneg_right l p.le,
      mul_le_mul_of_nonneg_right (mn (row s) (selected F v h s) (flag F v s)) hb.le]

variable [Fintype L] [Fintype H]

def budgetAt (L : Type) [Fintype L] (t : Node X C) :=
  income (row t) + Fintype.card L * (20:ℝ)

def ε (H L : Type) [Fintype H] [Fintype L] : ℝ :=
  1 / (100*(Fintype.card H + 2 : ℝ)*Fintype.card (Pos ⊕ L))

def newPrice (F : C → Pos → X) (P : Scale X C) (B : ℝ) (t : Node X C) (i : Pos ⊕ L) :=
  raw F P B t i / budgetAt L t

def supplyAll (H : Type) [Fintype H] (F : C → Pos → X) (P : Scale X C) (B : ℝ)
    (t : Node X C) (i : Pos ⊕ L) :=
  stock F P B t i + Fintype.card H * (ε H L / raw F P B t i)

def wealth (L : Type) [Fintype L] (t : Node X C) : Bool ⊕ H → ℝ
  | .inl _ => 1
  | .inr _ => Fintype.card (Pos ⊕ L) * ε H L / budgetAt L t

def allShares (F : C → Pos → X) (P : Scale X C) (B : ℝ) (v : X → Bool) :
    Bool ⊕ H → Node X C → Pos ⊕ L → ℝ
  | .inl h => main F P B v h
  | .inr _ => fun t i => ε H L / raw F P B t i

theorem card_ge (L : Type) [Fintype L] : 1 ≤ (Fintype.card (Pos ⊕ L) : ℝ) := by
  rw [Fintype.card_sum,Reduction.pos_card]
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card L)]

theorem epsilon_pos (H L : Type) [Fintype H] [Fintype L] : 0 < ε H L := by
  have h : 0 < (Fintype.card (Pos ⊕ L) : ℝ) := lt_of_lt_of_le zero_lt_one (card_ge L)
  unfold ε
  positivity

theorem budget_pos (L : Type) [Fintype L] (t : Node X C) : 0 < budgetAt L t :=
  add_pos_of_pos_of_nonneg (income_pos _) (by positivity)

theorem wealth_pos (L : Type) [Fintype L] (t : Node X C) (h : Bool ⊕ H) :
    0 < wealth L t h := by
  cases h
  · exact zero_lt_one
  · exact div_pos (mul_pos (lt_of_lt_of_le zero_lt_one (card_ge L)) (epsilon_pos H L)) (budget_pos L t)

theorem price_pos_all (hp : ∀ g, 0 < P g) (hb : 0 < B) (t) (i : Pos ⊕ L) :
    0 < newPrice F P B t i := div_pos (raw_pos hp hb _ _) (budget_pos L _)

theorem shares_pos (hp : ∀ g, 0 < P g) (hb : 0 < B) (v : X → Bool)
    (h : Bool ⊕ H) (t) (i : Pos ⊕ L) : 0 < allShares F P B v h t i := by
  rcases h with h | h
  · cases i
    · exact positive hp _ _ _ _
    · exact div_pos (by norm_num) hb
  · exact div_pos (epsilon_pos H L) (raw_pos hp hb _ _)

theorem market_clear (hp : ∀ g, 0 < P g) (v : X → Bool) (t) (i : Pos ⊕ L) :
    ∑ h : Bool ⊕ H, allShares F P B v h t i = supplyAll H F P B t i := by
  rw [Fintype.sum_sum_type]
  simp only [supplyAll, allShares, Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  congr 1
  cases i
  · exact clears hp v _ _
  · rw [show (Finset.univ : Finset Bool) = {true,false} by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [main,stock]
    ring


theorem all_exhaust (hp : ∀ g, 0 < P g) (hb : 0 < B) (v : X → Bool) (t)
    (h : Bool ⊕ H) :
    ∑ i : Pos ⊕ L, newPrice F P B t i * allShares F P B v h t i = wealth L t h := by
  simp only [newPrice,div_mul_eq_mul_div, ← Finset.sum_div]
  rcases h with h | h
  · have old (i : Pos) :
        raw F P B t (Sum.inl i : Pos ⊕ L) * allShares F P B v (Sum.inl h : Bool ⊕ H) t (Sum.inl i : Pos ⊕ L) =
        price F P t i * bundle F P v h t i * income (row t) := by
      simp only [raw,allShares,main]
      ring
    rw [Fintype.sum_sum_type]
    simp only [old, ← Finset.sum_mul,exhaust hp]
    simp only [allShares,main,raw,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,mul_div_cancel₀ _ hb.ne',one_mul,wealth]
    exact div_self (budget_pos L t).ne'
  · simp only [allShares,mul_div_cancel₀ _ (raw_pos hp hb _ _).ne',
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,wealth]

def newIndex (L : Type) [Fintype L] (α : ℝ) (F : C → Pos → X) (v : X → Bool)
    (h : Bool) (t : Node X C) :=
  index α F v h t / income (row t) * budgetAt L t

theorem reduced (ha : 0 < α) (v : X → Bool) (h t) (i : Pos) :
    newIndex L α F v h t * (newPrice F P B t (Sum.inl i : Pos ⊕ L) / α) =
    index α F v h t * (price F P t i / α) := by
  have a := budget_pos L t
  have b := income_pos (row t)
  simp only [newIndex,newPrice,raw]
  field_simp
  ring

theorem added (ha : 0 < α) (v : X → Bool) (h t) (j : L) :
    newIndex L α F v h t * (newPrice F P B t (.inr j) / α) =
    (mu (row t) (selected F v h t) (flag F v t) : ℝ) * B / 20 := by
  have a := budget_pos L t
  have b := income_pos (row t)
  simp only [newIndex,newPrice,raw,index]
  field_simp
  ring


theorem main_support (ha : 0 < α) (hp : ∀ g, 0 < P g) (sep : separated P)
    (hb : 0 < B) (big : ∀ g, 1000*P g ≤ B) (hv : Satisfies F v) (h) :
    Supported (fun t (i : Pos ⊕ L) => newPrice F P B t i / α) (main F P B v h) := by
  refine ⟨newIndex L α F v h,fun t =>
    mul_pos (div_pos (index_pos ha v _ _) (income_pos _)) (budget_pos L _),?_⟩
  intro t i s j gt
  rcases i with i|i <;> rcases j with j|j
  · rw [reduced ha,reduced ha]
    simp only [price,slope_eq ha]
    exact fall hp sep hv h _ _ _ _ gt
  · rw [reduced ha,added ha]
    simp only [price,slope_eq ha]
    exact (far hp hb big v h t ((physical F t).symm i) s).2
  · exact (lt_asymm gt (far hp hb big v h s ((physical F s).symm j) t).1).elim
  · exact (lt_irrefl _ gt).elim

theorem extra_support (ha : 0 < α) (hp : ∀ g, 0 < P g) (hb : 0 < B) (v : X → Bool) (h : H) :
    Supported (fun t (i : Pos ⊕ L) => newPrice F P B t i / α)
      (allShares F P B v (.inr h)) := by
  have ep := epsilon_pos H L
  refine ⟨fun t => α * budgetAt L t / ε H L,
    fun t => div_pos (mul_pos ha (budget_pos L _)) ep, ?_⟩
  have identity (t) (i : Pos ⊕ L) :
      α * budgetAt L t / ε H L * (newPrice F P B t i / α) = raw F P B t i / ε H L := by
    have q := budget_pos L t
    unfold newPrice
    field_simp
    ring
  intro t i s j lt
  rw [identity,identity]
  unfold allShares at lt
  rw [div_lt_div_iff₀ (raw_pos hp hb _ _) (raw_pos hp hb _ _)] at lt
  exact div_lt_div_of_pos_right (lt_of_mul_lt_mul_left lt ep.le) ep

def Rationalized (H L : Type) [Fintype H] [Fintype L] (F : C → Pos → X) (P : Scale X C)
    (B α : ℝ) (common strict : Prop) :=
  ∃ x : Bool ⊕ H → Node X C → Pos ⊕ L → ℝ,
    (∀ h t i, 0 ≤ x h t i) ∧ (∀ t i, ∑ h, x h t i = supplyAll H F P B t i) ∧
    (∀ h t, ∑ i, newPrice F P B t i * x h t i = wealth L t h) ∧
    ∀ h, ∃ u : Pos ⊕ L → ℝ → ℝ, (∀ i, IncreasingConcave (u i)) ∧
      (strict → ∀ i, Bernoulli (u i)) ∧ (common → ∀ i j, u i = u j) ∧
      ∀ t, Optimal (newPrice F P B t) (fun _ => α) (x h t) u

theorem accept [Fintype (Node X C)] (ha : 0 < α) (hp : ∀ g, 0 < P g)
    (hb : 0 < B) (sep : separated P) (big : ∀ g, 1000*P g ≤ B) (hv : Satisfies F v) :
    Rationalized H L F P B α common strict := by
  refine ⟨allShares F P B v,fun h t i => (shares_pos hp hb v h t i).le,
    market_clear hp v,fun h t => all_exhaust hp hb v t h,?_⟩
  intro h
  have support : Supported (fun t i => newPrice F P B t i / α)
      (allShares F P B v h (L := L)) := by
    cases h with
    | inl a => exact main_support ha hp sep hb big hv a
    | inr a => exact extra_support ha hp hb v a
  obtain ⟨u,hu,ho⟩ := eu_suff (price_pos_all hp hb) (fun _ _ => ha)
    (fun t i => (shares_pos hp hb v h t i).le) support
  exact ⟨fun _ => u,fun _ => ⟨hu.1,hu.2.1,hu.2.2.concaveOn⟩,fun _ _ => hu,
    fun _ _ _ => rfl,ho⟩


theorem totals_small (H L : Type) [Fintype H] [Fintype L] :
    (Fintype.card H : ℝ) * ε H L ≤ 1/100 ∧
    (Fintype.card H : ℝ) * (Fintype.card (Pos ⊕ L) * ε H L) ≤ 1/100 := by
  let m := (Fintype.card H : ℝ)
  let n := (Fintype.card (Pos ⊕ L) : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hn : 1 ≤ n := card_ge L
  have pos : 0 < 100*(m+2)*n := mul_pos (by linarith) (by linarith)
  unfold ε
  simp only [← mul_div_assoc,mul_one]
  rw [div_le_div_iff₀ pos (by norm_num),div_le_div_iff₀ pos (by norm_num)]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hn hm]

theorem principal_bounds (hp : ∀ g, 0 < P g) (hb : 0 < B)
    {x : Bool ⊕ H → Node X C → Pos ⊕ L → ℝ}
    (hx : ∀ h t i, 0 ≤ x h t i) (clear : ∀ t i, ∑ h, x h t i = supplyAll H F P B t i)
    (budget : ∀ h t, ∑ i, newPrice F P B t i * x h t i = wealth L t h)
    (t : Node X C) (i : Pos ⊕ L) :
    let a := raw F P B t i
    a * stock F P B t i - 1/100 ≤ a * (x (.inl true) t i + x (.inl false) t i) ∧
    ∀ h : Bool, a * x (.inl h) t i ≤ a * stock F P B t i + 1/100 := by
  have rp := raw_pos (F := F) hp hb t i
  have single (h : H) :
      raw F P B t i * x (.inr h) t i ≤ Fintype.card (Pos ⊕ L) * ε H L := by
    have cap : newPrice F P B t i * x (.inr h) t i ≤ wealth L t (.inr h) := by
      rw [← budget]
      exact Finset.single_le_sum (f := fun j => newPrice F P B t j * x (.inr h) t j)
        (fun j _ => mul_nonneg (price_pos_all hp hb _ _).le (hx _ _ _)) (Finset.mem_univ _)
    simp only [newPrice,wealth,div_mul_eq_mul_div] at cap
    exact (div_le_div_iff_of_pos_right (budget_pos L t)).mp cap
  have sums := Finset.sum_le_sum (s := Finset.univ) (fun h _ => single h)
  simp only [← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at sums
  have zero := mul_nonneg rp.le
    (Finset.sum_nonneg (s := Finset.univ) (fun h _ => hx (.inr h) t i))
  have pos := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card H)) (epsilon_pos H L).le
  have e := clear t i
  rw [Fintype.sum_sum_type,show (Finset.univ : Finset Bool) = {true,false} by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton] at e
  have eq := congrArg (fun z => raw F P B t i * z) e
  simp only [supplyAll,mul_add] at eq
  rw [mul_left_comm (raw F P B t i) (Fintype.card H : ℝ),mul_div_cancel₀ _ rp.ne'] at eq
  dsimp only
  constructor
  · linarith only [eq,sums,(totals_small H L).2,pos]
  · intro h
    cases h <;> linarith only [eq,zero,(totals_small H L).1,
      mul_nonneg rp.le (hx (.inl false) t i),mul_nonneg rp.le (hx (.inl true) t i)]


theorem own_offer (L : Type) (hp : ∀ g, 0 < P g) (t : Node X C) :
    let i := (Sum.inl (physical F t .a) : Pos ⊕ L)
    raw F P B t i = 1.01 * P (sector F t .a) ∧
    raw F P B t i * stock F P B t i = ownBudget (cls t) := by
  simp only [raw,stock,price,priceAt,supply,supplyAt,Equiv.symm_apply_apply]
  rw [div_mul_cancel₀ _ (income_pos _).ne',own_cls,
      mul_div_cancel₀ _ (mul_pos (mark_pos _) (hp _)).ne']
  norm_num [mark]

theorem target_offer (L : Type) (hp : ∀ g, 0 < P g) {s t : Node X C} (e : Edge F s t) :
    let i := (Sum.inl (physical F t .a) : Pos ⊕ L)
    raw F P B s i = P (sector F t .a) ∧
    raw F P B s i * stock F P B s i = targetBudget (cls t) := by
  dsimp only [raw,stock]
  rw [(offer s t e).1,(offer s t e).2,div_mul_cancel₀ _ (income_pos _).ne',mul_div_cancel₀ _ (hp _).ne']
  exact ⟨rfl,rfl⟩

theorem recover [Fintype (Node X C)] (ha : 0 < α) (hp : ∀ g, 0 < P g) (hb : 0 < B)
    (rat : Rationalized H L F P B α common strict) : Satisfiable F := by
  obtain ⟨x,hx,clear,ex,hu⟩ := rat
  have hμ (h : Bool) : ∃ μ : Node X C → ℝ, (∀ t, 0 < μ t) ∧
      ∀ t (i : Pos ⊕ L) s, x (.inl h) s i < x (.inl h) t i →
      μ t * (newPrice F P B t i / α) ≤ μ s * (newPrice F P B s i / α) := by
    obtain ⟨u,inc,_,_,ho⟩ := hu (.inl h)
    exact (lemma1_additive_weak (price_pos_all hp hb) (fun _ _ => ha) (hx (.inl h))).mpr ⟨u,inc,ho⟩
  choose μ pos rule using hμ
  let i := fun t => (Sum.inl (physical F t .a) : Pos ⊕ L)
  apply extract cls (fun t => P (sector F t .a)) (1/100)
    (fun h t => x (.inl h) t (i t)) (fun h t => μ h t / budgetAt L t)
    (fun h s t => x (.inl h) s (i t)) (fun _ => hp _) (by norm_num) le_rfl
    (fun h t => div_pos (pos _ _) (budget_pos L _))
  · intro t
    have low := (principal_bounds hp hb hx clear ex t (i t)).1
    have atOwn := own_offer (F := F) (B := B) L hp t
    unfold i at low
    rw [atOwn.2,atOwn.1] at low
    rw [show (1:ℝ)+1/100=1.01 by norm_num]
    exact low
  · intro h s t e
    have high := (principal_bounds hp hb hx clear ex s (i t)).2 h
    have atTarget := target_offer (B := B) L hp e
    unfold i at high
    rw [atTarget.2,atTarget.1] at high
    exact high
  · intro h s t e lt
    have cmp := rule h t (i t) s lt
    unfold i newPrice at cmp
    rw [(own_offer (F := F) (B := B) L hp t).1,(target_offer (B := B) L hp e).1] at cmp
    exact unscale ha (budget_pos L _) (budget_pos L _) cmp


variable [Fintype X] [Fintype C]

def top (X C : Type) [Fintype X] [Fintype C] : ℝ :=
  1000 ^ (Fintype.card (Sector X C)+1)

theorem top_pos : 0 < top X C := by unfold top; positivity

theorem top_gap (g : Sector X C) : 1000 * powers rank g ≤ top X C := by
  unfold powers top
  rw [mul_comm,← pow_succ]
  have h : rank g ≤ Fintype.card (Sector X C) := (Fintype.equivFin _ g).isLt
  exact pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ h)

/-- The economic reduction in Theorem 6 and the positive-income extension
in Corollary 2. There are two principal consumers plus H, and three
original goods plus L. With H empty all observed incomes are exactly one.
The numbers of agents and goods are independent of the Boolean instance. -/
theorem signed_to_economy (G : C → Pos → X × Bool) (ha : 0 < α) :
    Rationalized H L (Reduction.mono G) (powers rank)
      (top (Reduction.Copy X C) (Reduction.Row X C)) α common strict ↔
      Selection.ThreeSAT G := by
  rw [← Reduction.monotone_iff]
  constructor
  · exact recover ha (fun _ => pow_pos (by norm_num) _) top_pos
  · rintro ⟨v,hv⟩
    exact accept ha (fun _ => pow_pos (by norm_num) _) top_pos (power_gap rank_injective) top_gap hv

theorem signed_to_expected_utility (G : C → Pos → X × Bool) :
    Rationalized H L (Reduction.mono G) (powers rank)
      (top (Reduction.Copy X C) (Reduction.Row X C))
      (1 / Fintype.card (Pos ⊕ L)) True strict ↔ Selection.ThreeSAT G :=
  signed_to_economy G (div_pos zero_lt_one (lt_of_lt_of_le zero_lt_one (card_ge L)))

theorem signed_to_additive (G : C → Pos → X × Bool) :
    Rationalized H L (Reduction.mono G) (powers rank)
      (top (Reduction.Copy X C) (Reduction.Row X C)) 1 False strict ↔ Selection.ThreeSAT G :=
  signed_to_economy G zero_lt_one

end
end Equilibrium.Reductions.K.More


namespace Equilibrium.Reductions.K.More

/-! ## Data restrictions for the extended construction -/

noncomputable section

def Fractional (x : ℝ) : Prop := ∃ q : ℚ, (q : ℝ) = x

theorem Fractional.ofNat (n : ℕ) : Fractional (n : ℝ) := ⟨n,by simp⟩

theorem Fractional.div {x y : ℝ} (hx : Fractional x) (hy : Fractional y) :
    Fractional (x/y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a/b,by push_cast; rfl⟩

theorem Fractional.mul {x y : ℝ} (hx : Fractional x) (hy : Fractional y) :
    Fractional (x*y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a*b,by push_cast; rfl⟩

theorem Fractional.add {x y : ℝ} (hx : Fractional x) (hy : Fractional y) :
    Fractional (x+y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a+b,by push_cast; rfl⟩

theorem income_rat (r : Row) : Fractional (income r) := by
  cases r
  · exact ⟨35/2, by norm_num [income]⟩
  · exact ⟨63,by norm_num [income]⟩
  · exact ⟨71,by norm_num [income]⟩
  · exact ⟨311,by norm_num [income]⟩

theorem total_rat (k : Class) (j : Pos) : Fractional (total k j) := by
  cases k <;> cases j <;> simp only [total]
  · exact ⟨11,by norm_num⟩
  · exact ⟨4,by norm_num⟩
  · exact ⟨4,by norm_num⟩
  · exact ⟨42,by norm_num⟩
  · exact ⟨20,by norm_num⟩
  · exact ⟨20,by norm_num⟩
  · exact ⟨202,by norm_num⟩
  · exact ⟨80,by norm_num⟩
  · exact ⟨80,by norm_num⟩
  · exact ⟨400,by norm_num⟩
  · exact ⟨400,by norm_num⟩
  · exact ⟨400,by norm_num⟩

theorem mark_rat (i : Pos) : Fractional (mark i) := by
  unfold mark
  split
  · exact ⟨101/100,by norm_num⟩
  · exact ⟨1,by norm_num⟩

theorem base_rat (n : ℕ) : Fractional (1000^n) := ⟨1000^n,by push_cast; rfl⟩

variable {X C H L : Type}

theorem raw_rat [Fintype X] [Fintype C] (F : C → Pos → X) (t : Node X C) (i : Pos ⊕ L) :
    Fractional (raw F (powers rank) (top X C) t i) := by
  cases i
  · simp only [raw,price,priceAt,div_mul_cancel₀ _ (income_pos _).ne']
    exact (mark_rat _).mul (base_rat _)
  · exact base_rat _

theorem stock_rat [Fintype X] [Fintype C] (F : C → Pos → X) (t : Node X C) (i : Pos ⊕ L) :
    Fractional (stock F (powers rank) (top X C) t i) := by
  cases i
  · exact (total_rat _ _).div ((mark_rat _).mul (base_rat _))
  · exact Fractional.div ⟨40,by norm_num⟩ (base_rat _)

theorem eps_rat (H L : Type) [Fintype H] [Fintype L] : Fractional (ε H L) := by
  exact Fractional.div ⟨1,by norm_num⟩
    ((Fractional.mul ⟨100,by norm_num⟩ ((Fractional.ofNat _).add ⟨2,by norm_num⟩)).mul
      (Fractional.ofNat _))

theorem budget_rat (L : Type) [Fintype L] (t : Node X C) : Fractional (budgetAt L t) :=
  (income_rat _).add ((Fractional.ofNat _).mul ⟨20,by norm_num⟩)

theorem supply_pos [Fintype L] (H : Type) [Fintype H]
    {F : C → Pos → X} {P : Scale X C} {B : ℝ} (hp : ∀ g, 0 < P g) (hb : 0 < B)
    (t : Node X C) (i : Pos ⊕ L) : 0 < supplyAll H F P B t i := by
  rw [← market_clear hp (fun _ => true)]
  apply Finset.sum_pos
  · exact fun h _ => shares_pos hp hb _ h _ _
  · exact ⟨.inl true,Finset.mem_univ _⟩


/-- All observed prices, supplies and incomes are positive rational numbers. -/
theorem valid_data [Fintype X] [Fintype C] [Fintype H] [Fintype L]
    (F : C → Pos → X) (t : Node X C) (i : Pos ⊕ L) (h : Bool ⊕ H) :
    let p := newPrice F (powers rank) (top X C) t i
    let s := supplyAll H F (powers rank) (top X C) t i
    let w := wealth L t h
    (0 < p ∧ Fractional p) ∧ (0 < s ∧ Fractional s) ∧ (0 < w ∧ Fractional w) := by
  have hp (g : Sector X C) : 0 < powers rank g := pow_pos (by norm_num) _
  refine ⟨⟨price_pos_all hp top_pos _ _, (raw_rat F t i).div (budget_rat L t)⟩,
    ⟨supply_pos H hp top_pos _ _, (stock_rat F t i).add
      ((Fractional.ofNat _).mul ((eps_rat H L).div (raw_rat F t i)))⟩,wealth_pos _ _ _,?_⟩
  cases h
  · exact ⟨1,by norm_num [wealth]⟩
  · exact ((Fractional.ofNat _).mul (eps_rat H L)).div (budget_rat L t)

theorem principal_wealth [Fintype L] (t : Node X C) (h : Bool ⊕ Empty) :
    wealth L t h = 1 := by cases h with
  | inl _ => rfl
  | inr e => exact e.elim

end
end Equilibrium.Reductions.K.More

