import Equilibrium.LinearGuess

/-!
# Rational LP verifiers for observed and hidden incomes

An assignment consists of quantities and one scalar per person and date.
The scalar is an ordinal utility level in the unrestricted case, and the
marginal utility of income for the separable models. All disjunctions are
resolved by one bit per row before a single rational LP feasibility test.
-/

namespace Equilibrium.Certificates

open CommonBeliefs Reductions
open scoped Classical
noncomputable section

abbrev Var (H T S : Type) := (H × T × S) ⊕ (H × T)
abbrev BaseRows (H T S : Type) := (H × T × S) ⊕ (T × S) ⊕ (H × T)
abbrev GeneralRows (H T S : Type) := BaseRows H T S ⊕ (H × T × T × Bool)
abbrev SepRows (H T S : Type) := BaseRows H T S ⊕ (H × T) ⊕ (H × T × S × T × S)

variable {H T S : Type}

def reals (p : T → S → ℚ) (t : T) (i : S) : ℝ := p t i

theorem positive {p : T → S → ℚ} (hp : ∀ t i, 0 < p t i) (t i) : 0 < reals p t i := by
  unfold reals
  exact_mod_cast hp t i

abbrev Plan (H T S : Type) := H → T → S → ℝ
abbrev Values (H T : Type) := H → T → ℝ

def point (x : Plan H T S) (v : Values H T) : Var H T S → ℝ
  | .inl (h,t,i) => x h t i
  | .inr (h,t) => v h t

def const (q : ℚ) : Form (Var H T S) :=
  ⟨fun | none => q | some _ => 0⟩

def single (j : Var H T S) (q : ℚ) : Form (Var H T S) :=
  ⟨fun u => if u = some j then q else 0⟩

def bill (p : T → S → ℚ) (h : H) (t r : T) : Form (Var H T S) :=
  ⟨fun | some (.inl (a,u,i)) => if a = h then if u = r then p t i else 0 else 0
       | _ => 0⟩

def aggregate (t : T) (i : S) : Form (Var H T S) :=
  ⟨fun | some (.inl (_,r,j)) => if r = t then if j = i then 1 else 0 else 0
       | _ => 0⟩

def baseTable (p w : T → S → ℚ) (m : Option (H → T → ℚ)) :
    BaseRows H T S → Row (Var H T S)
  | .inl a => ⟨const 0,.weak,single (.inl a) 1⟩
  | .inr (.inl (t,i)) => ⟨aggregate t i,.equal,const (w t i)⟩
  | .inr (.inr (h,t)) => match m with
    | none => ⟨const 0,.equal,const 0⟩
    | some y => ⟨bill p h t t,.equal,const (y h t)⟩

def generalTable (p w : T → S → ℚ) (m : H → T → ℚ) :
    Table (GeneralRows H T S) (Var H T S)
  | .inl a, _ => baseTable p w (some m) a
  | .inr (h,t,r,false), false => ⟨const (m h t),.strict,bill p h t r⟩
  | .inr (h,t,r,false), true => ⟨single (.inr (h,r)) 1,.weak,single (.inr (h,t)) 1⟩
  | .inr (h,t,r,true), false => ⟨const (m h t),.weak,bill p h t r⟩
  | .inr (h,t,r,true), true => ⟨single (.inr (h,r)) 1,.strict,single (.inr (h,t)) 1⟩

def sepTable (p w : T → S → ℚ) (m : Option (H → T → ℚ)) (π : T → S → ℚ)
    (eu strict : Bool) : Table (SepRows H T S) (Var H T S)
  | .inl a, _ => baseTable p w m a
  | .inr (.inl a), _ => ⟨const 0,.strict,single (.inr a) 1⟩
  | .inr (.inr (h,t,i,r,j)), false => ⟨single (.inl (h,t,i)) 1,.weak,single (.inl (h,r,j)) 1⟩
  | .inr (.inr (h,t,i,r,j)), true =>
    if eu = true ∨ i = j then
      ⟨single (.inr (h,t)) (p t i / π t i),if strict then .strict else .weak,
        single (.inr (h,r)) (p r j / π r j)⟩
    else ⟨const 0,.equal,const 0⟩

variable [Fintype H] [Fintype T] [Fintype S]
variable (p w : T → S → ℚ) (m : H → T → ℚ) (π : T → S → ℚ)

theorem point_iff {R : Type} [Fintype R] (A : Table R (Var H T S)) :
    (∃ b, verifies A b) ↔
      ∃ x v, ∀ r, (A r false).holds (point x v) ∨ (A r true).holds (point x v) := by
  rw [guess_iff]
  constructor
  · rintro ⟨z,hz⟩
    let x := fun h t i => z (.inl (h,t,i))
    let v := fun h t => z (.inr (h,t))
    have he : point x v = z := by
      funext a
      rcases a with ⟨_,_,_⟩|⟨_,_⟩ <;> rfl
    exact ⟨x,v,by rwa [he]⟩
  · rintro ⟨x,v,h⟩
    exact ⟨point x v,h⟩

@[simp] theorem const_val (q : ℚ) (z : Var H T S → ℝ) :
    (const q).value z = q := by simp [const,Form.value]

@[simp] theorem single_val (j : Var H T S) (q : ℚ) (z : Var H T S → ℝ) :
    (single j q).value z = (q : ℝ) * z j := by
  simp [single,Form.value,ite_mul,apply_ite Rat.cast, -Fintype.sum_sum_type]

@[simp] theorem bill_val (x : Plan H T S) (v : Values H T) (h t r) :
    (bill p h t r).value (point x v) = ∑ i, reals p t i * x h r i := by
  simp [bill,Form.value,Fintype.sum_sum_type,Fintype.sum_prod_type,ite_mul,
    ← Finset.ite_sum_zero,apply_ite Rat.cast,point,reals]

@[simp] theorem aggregate_val (x : Plan H T S) (v : Values H T) (t i) :
    (aggregate t i).value (point x v) = ∑ h, x h t i := by
  simp [aggregate,Form.value,Fintype.sum_sum_type,Fintype.sum_prod_type,ite_mul,
    ← Finset.ite_sum_zero,apply_ite Rat.cast,point]


def Clears (w : T → S → ℚ) (x : Plan H T S) :=
  (∀ h t i, 0 ≤ x h t i) ∧ (∀ t i, ∑ h, x h t i = reals w t i)

def Budget (p : T → S → ℚ) (m : Option (H → T → ℚ)) (x : Plan H T S) :=
  match m with
  | none => True
  | some y => ∀ h t, (∑ i, reals p t i * x h t i) = (y h t : ℝ)

theorem base_iff (y : Option (H → T → ℚ)) (x : Plan H T S) (v : Values H T) :
    (∀ a, (baseTable p w y a).holds (point x v)) ↔ Clears w x ∧ Budget p y x := by
  cases y <;> simp only [Sum.forall, Prod.forall, baseTable, Row.holds, const_val,
    single_val, bill_val, aggregate_val, Rat.cast_one, Rat.cast_zero, one_mul, point,
    Clears, reals, Budget] <;> tauto

def General [Nonempty S] (p w : T → S → ℚ) (m : H → T → ℚ) (hp : ∀ t i, 0 < p t i) : Prop :=
  ∃ x : Plan H T S, Clears w x ∧ Budget p (some m) x ∧
    ∀ h, (vectorBudgets (reals p) (positive hp)).Rational (x h)

def Ordinal (p : T → S → ℚ) (m : H → T → ℚ) (x : Plan H T S) (v : Values H T) : Prop :=
  ∀ h t r, ((∑ i, reals p t i * x h r i) ≤ (m h t : ℝ) → v h r ≤ v h t) ∧
    ((∑ i, reals p t i * x h r i) < (m h t : ℝ) → v h r < v h t)

theorem general_check (x : Plan H T S) (v : Values H T) :
    (∀ r, (generalTable p w m r false).holds (point x v) ∨
      (generalTable p w m r true).holds (point x v)) ↔
      (Clears w x ∧ Budget p (some m) x) ∧ Ordinal p m x v := by
  rw [Sum.forall]
  apply and_congr
  · simp only [generalTable,or_self]
    exact base_iff _ _ _ _ _
  · simp only [Prod.forall, Bool.forall_bool, generalTable, Row.holds, const_val,
      single_val, bill_val, Rat.cast_one, one_mul, point, Ordinal]
    exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => by
      simp only [imp_iff_not_or,not_le,not_lt]


/-- Theorem A.1, with a linear ordinal witness replacing graph closure. -/
theorem general_iff [Nonempty S] [Nonempty T] (hp : ∀ t i, 0 < p t i) :
    General p w m hp ↔ ∃ b, verifies (generalTable p w m) b := by
  rw [point_iff]
  simp only [general_check]
  let c (x : Plan H T S) h t r := ∑ i, reals p t i * x h r i
  constructor
  · rintro ⟨x,hx,hb,hr⟩
    have af (h : H) : Afriat (c x h) :=
      (garp_iff_afriat _).mp ((rational_iff_garp _ _ (hx.1 h)).mp (hr h))
    unfold Afriat at af
    choose v l hl rule using af
    refine ⟨x,v,⟨hx,hb⟩,fun h t r => ?_⟩
    have e : c x h t t = (m h t : ℝ) := hb h t
    have cmp := rule h t r
    rw [e] at cmp
    exact ⟨fun le => cmp.trans (add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos (hl h t).le (sub_nonpos.mpr le))),
      fun lt => cmp.trans_lt (add_lt_of_neg_right _
        (mul_neg_of_pos_of_neg (hl h t) (sub_neg.mpr lt)))⟩
  · rintro ⟨x,v,⟨hx,hb⟩,hr⟩
    refine ⟨x,hx,hb,fun h => ?_⟩
    apply (rational_iff_garp _ _ (hx.1 h)).mpr
    change GARP (c x h)
    have e (t : T) : c x h t t = (m h t : ℝ) := hb h t
    exact garp_of_utility (v h)
      (fun t r htr => (hr h t r).1 (htr.trans_eq (e t)))
      (fun t r htr => (hr h t r).2 (htr.trans_eq (e t)))

def Convexity (strict : Bool) (x y : ℝ) := if strict then x < y else x ≤ y

/-- State independence across all coordinates when eu=true. Otherwise
each coordinate has its own increasing concave index. -/
def Individual (p π : T → S → ℚ) (eu strict : Bool) (x : T → S → ℝ) : Prop :=
  match eu, strict with
  | true, true => ∃ u, Bernoulli u ∧ ∀ t, Optimal (reals p t) (reals π t) (x t) (fun _ => u)
  | true, false => ∃ u, IncreasingConcave u ∧
      ∀ t, Optimal (reals p t) (reals π t) (x t) (fun _ => u)
  | false, true => ∃ u : S → ℝ → ℝ, (∀ i, Bernoulli (u i)) ∧
      ∀ t, Optimal (reals p t) (reals π t) (x t) u
  | false, false => ∃ u : S → ℝ → ℝ, (∀ i, IncreasingConcave (u i)) ∧
      ∀ t, Optimal (reals p t) (reals π t) (x t) u

def Multipliers (p π : T → S → ℚ) (eu strict : Bool)
    (x : T → S → ℝ) (v : T → ℝ) :=
  (∀ t, 0 < v t) ∧ ∀ t i r j, eu = true ∨ i = j → x r j < x t i →
    Convexity strict (v t * (reals p t i / reals π t i)) (v r * (reals p r j / reals π r j))

theorem individual_iff (eu strict : Bool) (hp : ∀ t i, 0 < p t i)
    (hπ : ∀ t i, 0 < π t i) (x : T → S → ℝ) (hx : ∀ t i, 0 ≤ x t i) :
    Individual p π eu strict x ↔ ∃ v, Multipliers p π eu strict x v := by
  cases eu <;> cases strict
  · simpa [Individual,Multipliers,Convexity] using
      (lemma1_additive_weak (positive hp) (positive hπ) hx).symm
  · simpa [Individual,Multipliers,Convexity] using
      (lemma1_additive (positive hp) (positive hπ) hx).symm
  · simpa [Individual,Multipliers,Convexity] using
      (lemma1_eu_weak (positive hp) (positive hπ) hx).symm
  · simpa [Individual,Multipliers,Convexity,Supported] using
      (lemma1_eu (positive hp) (positive hπ) hx).symm

def Separable (p w : T → S → ℚ) (m : H → T → ℚ) (π : T → S → ℚ) (eu strict : Bool) :=
  ∃ x : Plan H T S, Clears w x ∧ Budget p (some m) x ∧ ∀ h, Individual p π eu strict (x h)

theorem sep_check (y : Option (H → T → ℚ)) (eu strict : Bool)
    (x : Plan H T S) (v : Values H T) :
    (∀ r, (sepTable p w y π eu strict r false).holds (point x v) ∨
      (sepTable p w y π eu strict r true).holds (point x v)) ↔
      (Clears w x ∧ Budget p y x) ∧ ∀ h, Multipliers p π eu strict (x h) (v h) := by
  rw [Sum.forall]
  apply and_congr
  · simp only [sepTable,or_self]
    exact base_iff _ _ _ _ _
  · rw [Sum.forall]
    simp only [Prod.forall,Multipliers, forall_and]
    apply and_congr
    · simp [sepTable,Row.holds,point]
    · refine forall_congr' fun h => forall_congr' fun t => forall_congr' fun i =>
        forall_congr' fun r => forall_congr' fun j => ?_
      by_cases permit : eu = true ∨ i = j
      · cases strict <;>
          simp [sepTable,permit,Row.holds,point,Convexity,reals,imp_iff_not_or,mul_comm]
      · simp [sepTable,permit,Row.holds]


theorem supported_iff (y : Option (H → T → ℚ)) (eu strict : Bool)
    (hp : ∀ t i, 0 < p t i) (hπ : ∀ t i, 0 < π t i) :
    (∃ x : Plan H T S, Clears w x ∧ Budget p y x ∧ ∀ h, Individual p π eu strict (x h)) ↔
      ∃ b, verifies (sepTable p w y π eu strict) b := by
  rw [point_iff]
  simp only [sep_check]
  constructor
  · rintro ⟨x,hx,hb,hu⟩
    have hh := fun h => (individual_iff p π eu strict hp hπ _ (hx.1 h)).mp (hu h)
    choose v hv using hh
    exact ⟨x,v,⟨hx,hb⟩,hv⟩
  · rintro ⟨x,v,⟨hx,hb⟩,hv⟩
    exact ⟨x,hx,hb,fun h => (individual_iff p π eu strict hp hπ _ (hx.1 h)).mpr ⟨v h,hv h⟩⟩

theorem separable_iff (eu strict : Bool) (hp : ∀ t i, 0 < p t i) (hπ : ∀ t i, 0 < π t i) :
    Separable p w m π eu strict ↔ ∃ b, verifies (sepTable p w (some m) π eu strict) b :=
  supported_iff p w π (some m) eu strict hp hπ

theorem hidden_iff (H : Type) [Fintype H] (p w : T → S → ℚ) (π : S → ℚ)
    (hp : ∀ t i, 0 < p t i) (hπ : ∀ i, 0 < π i) :
    Rational H (reals p) (fun i => (π i : ℝ)) (reals w) ↔
      ∃ b, verifies (sepTable (H := H) p w none (fun _ => π) true true) b := by
  rw [← supported_iff p w _ _ true true hp (fun _ => hπ)]
  simp [Rational,Clears,Budget,Individual,reals,and_assoc]

  rfl

end
end Equilibrium.Certificates
