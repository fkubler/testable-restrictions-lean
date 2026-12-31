import Equilibrium.Supporting
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

/-! A common three-consumer reduction for Theorems 4 and 5, using the
stronger construction from Appendix J. Each date has three slots.
A permutation maps them to the three permanent consumers. -/
noncomputable section
namespace Equilibrium.ThreeAgents
open scoped Classical
open CommonBeliefs

abbrev Person := Fin 3
abbrev Formula (X C : Type) := C → Person → X × Bool
abbrev Var (X C : Type) := X ⊕ (C × Person)
abbrev Lit (X C : Type) := Var X C × Bool
abbrev Date (X C : Type) := Var X C ⊕ (C ⊕ (C × Person))
abbrev Bundle := Bool → ℝ
variable {X C : Type} (F : Formula X C)

def Satisfiable : Prop := ∃ v : X → Bool, ∀ i, ∃ j, v (F i j).1 = (F i j).2
def old (i : C) (j : Person) : Lit X C := (.inl (F i j).1,(F i j).2)

def label : Date X C → Person → Option (Lit X C)
  | .inl z, h => if h = 2 then none else some (z,decide (h = 0))
  | .inr (.inl i), h => some (.inr (i,h),true)
  | .inr (.inr (i,j)), h => if h = 0 then some (old F i j) else
      if h = 1 then some (.inr (i,j),false) else none

def person (s : Bool) : Person := if s then 0 else 1
def other (j h : Person) : Person := if j ≠ 2 ∧ h ≠ 2 then 2 else
  if j ≠ 1 ∧ h ≠ 1 then 1 else 0
def owner : Lit X C → Person
  | (.inl _,s) => person s
  | (.inr (i,j),s) => if s then j else other j (person (F i j).2)

def left : Date X C → Person
  | .inl z => owner F (z,true)
  | .inr (.inl _) => 0
  | .inr (.inr (i,j)) => person (F i j).2
def right : Date X C → Person
  | .inl z => owner F (z,false)
  | .inr (.inl _) => 1
  | .inr (.inr (i,j)) => other j (person (F i j).2)

def perm (a b k : Person) := if k = 0 then a else if k = 1 then b else other a b
def who (t : Date X C) := perm (left F t) (right F t)

private theorem separate : ∀ a b : Person, a ≠ other a b ∧ b ≠ other a b := by decide
private theorem inj : ∀ a b : Person, a ≠ b → ∀ i j, perm a b i = perm a b j → i = j := by decide

theorem assignment (t : Date X C) : Function.Bijective (who F t) := by
  have ne : left F t ≠ right F t := by
    rcases t with ((x|⟨i,j⟩)|i|⟨i,j⟩)
    · exact (by decide : (0 : Person) ≠ 1)
    · exact (separate j (person (F i j).2)).1
    · exact (by decide : (0 : Person) ≠ 1)
    · exact (separate j (person (F i j).2)).2
  exact (Finite.injective_iff_bijective).mp (fun i j => inj _ _ ne i j)

def cl : Date X C → Bool
  | .inl _ => false
  | .inr _ => true

def q (t : Date X C) : ℝ := if cl t then 10 else 2
def cost (t : Date X C) (x : Bundle) := q t * x false + x true
def gap : Date X C → ℝ
  | .inl _ => -1
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

variable (k : Lit X C → ℕ)
def base (l : Lit X C) : ℝ := 300 * k l
def start (t : Date X C) (h : Person) : ℝ :=
  match label F t h with
  | none => 0
  | some l => base k l

def income (t : Date X C) (h : Person) : ℝ :=
  match label F t h with
  | none => if cl t then 14 else 7
  | some l => q t * base k l + (base k l + 150)

def W (t : Date X C) := start F k t 0 + start F k t 1 + start F k t 2 + gap t
def V (t : Date X C) := income F k t 0 + income F k t 1 + income F k t 2 - q t * W F k t

def Clears (x : Date X C → Person → Bundle) : Prop :=
  (∀ t h g, 0 ≤ x t h g) ∧ (∀ t h, cost t (x t h) = income F k t h) ∧
  (∀ t, x t 0 false + x t 1 false + x t 2 false = W F k t) ∧
  ∀ t, x t 0 true + x t 1 true + x t 2 true = V F k t

/-- Only monotonicity in the second coordinate is needed for extraction. -/
def Rational (U : Person → Bundle → ℝ) : Prop :=
  (∀ h, ∀ x : Bundle, (∀ g, 0 ≤ x g) → ∀ y : Bundle, (∀ g, x g ≤ y g) →
    x true < y true → U h x < U h y) ∧
  ∃ x, Clears F k x ∧ ∀ t i, ∀ y : Bundle, (∀ g, 0 ≤ y g) →
    cost t y ≤ income F k t i → U (who F t i) y ≤ U (who F t i) (x t i)

def vi (b : Bool) : Person := if b then 0 else 1


/-- Stability of the extraction under small changes in the first-good total. -/
def Approximate (U : Person → Bundle → ℝ) : Prop :=
  (∀ h, ∀ x : Bundle, (∀ g, 0 ≤ x g) → ∀ y : Bundle, (∀ g, x g ≤ y g) →
    x true < y true → U h x < U h y) ∧
  ∃ x : Date X C → Person → Bundle,
    (∀ t h g, 0 ≤ x t h g) ∧ (∀ t h, cost t (x t h) = income F k t h) ∧
    (∀ t, W F k t - 1/10 ≤ x t 0 false + x t 1 false + x t 2 false ∧
      x t 0 false + x t 1 false + x t 2 false ≤ W F k t + 1/10) ∧ ∀ t i, ∀ y : Bundle, (∀ g, 0 ≤ y g) →
    cost t y ≤ income F k t i → U (who F t i) y ≤ U (who F t i) (x t i)

theorem extract_approximate {U : Person → Bundle → ℝ} (h : Approximate F k U) :
    Satisfiable F := by
  obtain ⟨inc,x,nonneg,budget,clear,opt⟩ := h
  let selected (l : Lit X C) := base k l < x (.inl l.1) (vi l.2) false
  have no (z : Var X C) : ¬ (selected (z,true) ∧ selected (z,false)) := by
    rintro ⟨a,b⟩
    have e := (clear (.inl z)).2
    simp [W,start,label,gap] at e
    change base k (z,true) < x (.inl z) 0 false at a
    change base k (z,false) < x (.inl z) 1 false at b
    linarith [nonneg (.inl z) 2 false]
  have force (l : Lit X C) (t : Date X C) (i : Person) (hc : cl t = true)
      (lab : label F t i = some l) (wh : who F t i = owner F l)
      (hi : base k l < x t i false) : selected l := by
    let r : Date X C := .inl l.1
    let j := vi l.2
    have lab' : label F r j = some l := by
      rcases l with ⟨v,b⟩; cases b <;> rfl
    have wh' : who F r j = owner F l := by
      rcases l with ⟨v,b⟩; cases b <;> rfl
    have eq := budget t i
    have eq' := budget r j
    have ht : q t = 10 := by simp [q,hc]
    have hr : q r = 2 := rfl
    have it : income F k t i = 10*base k l + (base k l + 150) := by simp [income,lab,ht]
    have ir : income F k r j = 2*base k l + (base k l + 150) := by simp [income,lab',hr]
    rw [cost,ht,it] at eq
    rw [cost,hr,ir] at eq'
    apply lt_of_not_ge
    intro low
    change x r j false ≤ base k l at low
    have pref := opt t i (x r j) (nonneg r j) (by rw [cost,ht,it]; linarith)
    let y : Bundle := fun g => if g then income F k r j - 2*x t i false else x t i false
    have gt : x t i true < y true := by
      change x t i true < income F k r j - 2*x t i false
      rw [ir]; linarith
    have weak (g : Bool) : x t i g ≤ y g := by cases g; exact le_rfl; exact gt.le
    have opt' := opt r j y (fun g => (nonneg t i g).trans (weak g))
      (by rw [cost,hr]; simp [y])
    have hlt := inc (owner F l) _ (nonneg t i) y weak gt
    rw [wh] at pref
    rw [wh'] at opt'
    exact not_lt_of_ge (opt'.trans pref) hlt
  let v : X → Bool := fun a => decide (selected (.inl a,true))
  refine ⟨v,fun i => ?_⟩
  have pos : ∃ j : Person, base k (.inr (i,j),true) < x (.inr (.inl i)) j false := by
    apply Classical.byContradiction; intro hh; push_neg at hh
    have e := (clear (.inr (.inl i))).1
    simp [W,start,label,gap] at e
    linarith [hh 0,hh 1,hh 2]
  obtain ⟨j,hj⟩ := pos
  have yes := force (.inr (i,j),true) (.inr (.inl i)) j rfl rfl
    (by fin_cases j <;> rfl) hj
  let t : Date X C := .inr (.inr (i,j))
  have small : x t 1 false ≤ base k (.inr (i,j),false) :=
    le_of_not_gt (fun h => no _ ⟨yes,force _ t 1 rfl rfl rfl h⟩)
  have ex : 10 * x t 2 false + x t 2 true = 14 := budget t 2
  have hi : base k (old F i j) < x t 0 false := by
    have e := (clear t).1
    change base k (old F i j) + base k (.inr (i,j),false) + 0 + 2 - 1/10 ≤ _ at e
    linarith [nonneg t 2 true]
  have hv := force (old F i j) t 0 rfl rfl rfl hi
  refine ⟨j,?_⟩
  unfold old at hv
  cases he : (F i j).2
  · rw [he] at hv
    have hn : ¬ selected (.inl (F i j).1,true) := fun h => no _ ⟨h,hv⟩
    simp [v,hn]
  · rw [he] at hv
    simp [v,hv]

theorem extract {U : Person → Bundle → ℝ} (h : Rational F k U) : Satisfiable F := by
  obtain ⟨inc,x,⟨nonneg,budget,clear,_⟩,opt⟩ := h
  refine extract_approximate F k (U := U) ⟨inc,x,nonneg,budget,?_,opt⟩
  intro t
  rw [clear t]
  constructor <;> linarith

end Equilibrium.ThreeAgents
