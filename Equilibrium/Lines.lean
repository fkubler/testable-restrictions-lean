import Equilibrium.Pairs
import Equilibrium.Graph
import Mathlib.Data.Fintype.Prod

/-! Reduction from two consumers to signed lower bounds. The projected
coordinates may be negative. Only the budget specialization needs positive prices. -/

noncomputable section
namespace Equilibrium
open scoped Classical
variable {T : Type*}

def cross (q m x : T → ℝ) (i j : T) : ℝ := q i * x j + (m j - q j * x j)
def kappa (q m : T → ℝ) (r s : T) : ℝ := (m s - m r) / (q s - q r)

@[simp] theorem own (q m x : T → ℝ) (i : T) : cross q m x i i = m i := by
  unfold cross; ring

def Tests (q m x : T → ℝ) :=
  ∀ r s, q r < q s →
    (kappa q m r s ≤ x s → kappa q m r s ≤ x r) ∧
    (kappa q m r s < x s → kappa q m r s < x r)

theorem tests_iff_garp (q m x : T → ℝ) : Tests q m x ↔ GARP (cross q m x) := by
  rw [Pairs.garp_iff_pairwise (c := cross q m x) q x (fun i => m i - q i * x i) (fun _ _ => rfl)]
  have cond (r s : T) (h : q r < q s) :
      (cross q m x r s ≤ m r ↔ kappa q m r s ≤ x s) ∧
      (m s ≤ cross q m x s r ↔ kappa q m r s ≤ x r) ∧
      (cross q m x s r ≤ m s ↔ x r ≤ kappa q m r s) ∧
      (m r ≤ cross q m x r s ↔ x s ≤ kappa q m r s) := by
    simp only [kappa, cross, div_le_iff₀ (sub_pos.mpr h), le_div_iff₀ (sub_pos.mpr h)]
    constructor
    · constructor <;> intro k <;> linarith
    constructor
    · constructor <;> intro k <;> linarith
    constructor <;> constructor <;> intro k <;> linarith
  unfold PairwiseGARP
  simp only [own]
  constructor
  · intro test r s hrs
    rcases lt_trichotomy (q r) (q s) with h|h|h
    · obtain ⟨a,b,_⟩ := cond r s h
      exact b.mpr ((test r s h).1 (a.mp hrs))
    · unfold cross at *
      rw [h] at hrs ⊢
      linarith
    · obtain ⟨_,_,a,b⟩ := cond s r h
      exact b.mpr (le_of_not_gt (fun k => not_lt_of_ge (a.mp hrs) ((test s r h).2 k)))
  · intro hp r s h
    obtain ⟨a,b,c,d⟩ := cond r s h
    exact ⟨fun u => b.mp (hp r s (a.mpr u)), fun u =>
      lt_of_not_ge (fun v => not_lt_of_ge (d.mp (hp s r (c.mpr v))) u)⟩

/-- Two sets of normalized incomes, total first coordinate and its feasible
interval for the first consumer. -/
structure Lines (T : Type*) where
  q : T → ℝ
  A : T → ℝ
  B : T → ℝ
  W : T → ℝ
  lo : T → ℝ
  hi : T → ℝ

namespace Lines
variable (D : Lines T)

def four (r s : T) : Finset (Bound T × Bound T) :=
  let a := kappa D.q D.A r s
  let b := kappa D.q D.B r s
  if D.q r < D.q s then
    {(⟨s,a,false⟩,⟨r,a,false⟩), (⟨s,a,true⟩,⟨r,a,true⟩),
     (⟨r,D.W r - b,false⟩,⟨s,D.W s - b,false⟩),
     (⟨r,D.W r - b,true⟩,⟨s,D.W s - b,true⟩)}
  else ∅

variable [Fintype T]

def graph : System T :=
  ⟨D.lo, D.hi, Finset.univ.biUnion (fun p : T × T => D.four p.1 p.2)⟩

theorem arcs_iff (u : T → ℝ) :
    (∀ a b, (a,b) ∈ D.graph.arcs → a.holds u → b.holds u) ↔
      Tests D.q D.A u ∧ Tests D.q D.B (fun i => D.W i - u i) := by
  have link : (∀ a b, (a,b) ∈ D.graph.arcs → a.holds u → b.holds u) ↔
      ∀ r s, ∀ e ∈ D.four r s, e.1.holds u → e.2.holds u := by
    constructor
    · rintro h r s ⟨a,b⟩ hm
      exact h a b (Finset.mem_biUnion.mpr ⟨(r,s), Finset.mem_univ _, hm⟩)
    · intro h a b he
      obtain ⟨⟨r,s⟩,_,hr⟩ := Finset.mem_biUnion.mp he
      exact h r s (a,b) hr
  rw [link]
  constructor
  · intro h
    constructor <;> intro r s hq <;> specialize h r s <;>
      simp only [four, if_pos hq, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq,
        weakHolds,strictHolds] at h
    · exact ⟨h.1,h.2.1⟩
    · obtain ⟨_,_,hw,hs⟩ := h
      dsimp only
      constructor
      · intro he
        by_contra! hk
        have := hs (by linarith)
        linarith
      · intro he
        by_contra! hk
        have := hw (by linarith)
        linarith
  · rintro ⟨ha,hb⟩ r s
    by_cases h : D.q r < D.q s
    · simp only [four, if_pos h, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq,
        weakHolds,strictHolds]
      obtain ⟨hw,hs⟩ := hb r s h
      dsimp only at hw hs
      refine ⟨(ha r s h).1,(ha r s h).2, ?_, ?_⟩
      · intro he
        by_contra! hk
        have := hs (by linarith)
        linarith
      · intro he
        by_contra! hk
        have := hw (by linarith)
        linarith
    · simp [four,h]

/-- The implication graph exactly solves the allocation problem whenever both
cross-cost matrices have a common one-parameter price representation. -/
theorem graph_iff : D.graph.accepts ↔ ∃ u : T → ℝ,
    (∀ i, D.lo i ≤ u i ∧ u i ≤ D.hi i) ∧
    GARP (cross D.q D.A u) ∧ GARP (cross D.q D.B (fun i => D.W i - u i)) := by
  rw [System.correct]
  apply exists_congr
  intro u
  unfold System.models
  rw [D.arcs_iff, tests_iff_garp, tests_iff_garp]
  rfl

end Lines
end Equilibrium
