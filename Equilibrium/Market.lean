import Equilibrium.Afriat
import Equilibrium.Lines

/-! Equations (1)–(5) and Theorem 2 with unrestricted continuous,
strictly increasing, concave preferences. Quantities may be zero. -/
noncomputable section
namespace Equilibrium
variable {T : Type*}

abbrev Bundle := ℝ × ℝ

def twoBudgets (q : T → ℝ) (hp : ∀ t, 0 < q t) : Budgets T Bundle where
  domain := {x | 0 ≤ x.1 ∧ 0 ≤ x.2}
  mix := fun a x y => (a * x.1 + (1-a) * y.1, a * x.2 + (1-a) * y.2)
  cost := fun t x => q t * x.1 + x.2
  cont := fun _ => (continuous_const.mul continuous_fst).add continuous_snd
  mono := by
    intro i x _ y _ h
    obtain ⟨hl,hr⟩ := h.le
    have := mul_le_mul_of_nonneg_left hl (hp i).le
    rcases lt_or_eq_of_le hl with hlt | he
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt (hp i)) hr
    · have hne : x.2 ≠ y.2 := fun he' => h.ne (Prod.ext he he')
      exact add_lt_add_of_le_of_lt this (lt_of_le_of_ne hr hne)
  linear := by intros; ring
  slack := by
    intro i x y hx h
    change 0 ≤ x.1 ∧ 0 ≤ x.2 at hx
    refine ⟨(x.1,q i * y.1 + y.2 - q i * x.1), ⟨hx.1,?_⟩, ?_, ?_⟩
    · dsimp; linarith [hx.2]
    · refine lt_of_le_of_ne ⟨le_rfl,?_⟩ ?_
      · dsimp; linarith
      · intro he
        have hle := congrArg Prod.snd he
        dsimp at hle
        linarith
    · dsimp; linarith

structure Market (T : Type*) where
  q : T → ℝ
  A : T → ℝ
  B : T → ℝ
  W : T → ℝ
  V : T → ℝ
  pos : ∀ t, 0 < q t
  balance : ∀ t, A t + B t = q t * W t + V t

namespace Market
variable (M : Market T)

def D := twoBudgets M.q M.pos

def lines : Lines T :=
  ⟨M.q,M.A,M.B,M.W,fun t => max 0 (M.W t - M.B t / M.q t),
    fun t => min (M.W t) (M.A t / M.q t)⟩

def feasible (x y : T → Bundle) : Prop :=
  ∀ t, x t ∈ M.D.domain ∧ y t ∈ M.D.domain ∧
    M.D.cost t (x t) = M.A t ∧ M.D.cost t (y t) = M.B t ∧
    (x t).1 + (y t).1 = M.W t ∧ (x t).2 + (y t).2 = M.V t

def equilibrium : Prop :=
  ∃ x y, M.feasible x y ∧ M.D.Rational x ∧ M.D.Rational y

def buy (m u : T → ℝ) (t : T) : Bundle := (u t, m t - M.q t * u t)

theorem parametrize (x y : T → Bundle) : M.feasible x y ↔
    ∃ u : T → ℝ, (∀ t, M.lines.lo t ≤ u t ∧ u t ≤ M.lines.hi t) ∧
      x = M.buy M.A u ∧ y = M.buy M.B (fun t => M.W t - u t) := by
  have bound (u : T → ℝ) (t : T) :
      (M.lines.lo t ≤ u t ∧ u t ≤ M.lines.hi t) ↔
        (0 ≤ u t ∧ 0 ≤ M.A t - M.q t * u t) ∧
        (0 ≤ M.W t - u t ∧ 0 ≤ M.B t - M.q t * (M.W t - u t)) := by
    change (max _ _ ≤ _ ∧ _ ≤ min _ _) ↔ _
    rw [max_le_iff,le_min_iff,sub_le_comm, le_div_iff₀ (M.pos t),le_div_iff₀ (M.pos t)]
    constructor
    · rintro ⟨⟨a,b⟩,c,d⟩
      exact ⟨⟨a,by linarith⟩,sub_nonneg.mpr c,by linarith⟩
    · rintro ⟨⟨a,b⟩,c,d⟩
      exact ⟨⟨a,by linarith⟩,by linarith,by linarith⟩
  constructor
  · intro h
    let u : T → ℝ := fun t => (x t).1
    have ha : x = M.buy M.A u := by
      funext t
      refine Prod.ext ?_ ?_
      · rfl
      have hh : M.q t * (x t).1 + (x t).2 = M.A t := (h t).2.2.1
      dsimp [buy,u]
      linarith
    have hb : y = M.buy M.B (fun t => M.W t - u t) := by
      funext t
      have hh : M.q t * (y t).1 + (y t).2 = M.B t := (h t).2.2.2.1
      have he := (h t).2.2.2.2.1
      have hw : M.W t - u t = (y t).1 := by unfold u; linarith
      apply Prod.ext <;> dsimp only [buy] <;> rw [hw]
      linarith
    refine ⟨u,fun t => (bound u t).mpr ?_,ha,hb⟩
    have h₁ := (h t).1
    have h₂ := (h t).2.1
    rw [ha] at h₁
    rw [hb] at h₂
    exact ⟨h₁,h₂⟩
  · rintro ⟨u,hu,rfl,rfl⟩ t
    obtain ⟨a,b⟩ := (bound u t).mp (hu t)
    refine ⟨a,b,?_,?_,?_,?_⟩ <;> dsimp [D,twoBudgets,buy] <;> linarith [M.balance t]

variable [Fintype T]

/-- Graph acceptance iff there is one clearing, budget-exhausting allocation
whose two cross-expenditure matrices satisfy all GARP cycles. -/
theorem graph_iff_garp :
    M.lines.graph.accepts ↔ ∃ x y, M.feasible x y ∧
      GARP (fun i j => M.D.cost i (x j)) ∧ GARP (fun i j => M.D.cost i (y j)) := by
  rw [Lines.graph_iff]
  constructor
  · rintro ⟨u,h,a,b⟩
    exact ⟨_,_,(M.parametrize _ _).mpr ⟨u,h,rfl,rfl⟩,a,b⟩
  · rintro ⟨x,y,h,a,b⟩
    obtain ⟨u,h',rfl,rfl⟩ := (M.parametrize x y).mp h
    exact ⟨u,h',a,b⟩

/-- Theorem 2, the economic equivalence for any nonempty finite sample. -/
theorem theorem2 [Nonempty T] : M.lines.graph.accepts ↔ M.equilibrium := by
  rw [M.graph_iff_garp]
  unfold equilibrium
  apply exists_congr
  intro x
  apply exists_congr
  intro y
  apply and_congr_right
  intro hf
  rw [rational_iff_garp _ _ (fun t => (hf t).1),
      rational_iff_garp _ _ (fun t => (hf t).2.1)]

end Market
end Equilibrium
