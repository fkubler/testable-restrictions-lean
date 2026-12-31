import Equilibrium.Pairs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-! Appendix A and Proposition 7. A local candidate can encode any
number of consumers. The sign of its cost against every budget is finite
information. The local representative is chosen by classical choice.
This theorem does not require the vertex enumeration of Appendix R. -/

noncomputable section
namespace Equilibrium.Signs
open scoped Classical
variable {H T X : Type*}

def sign (x : ℝ) : Fin 3 := if x < 0 then 0 else if x = 0 then 1 else 2

lemma sign_imp {x y : ℝ} (h : sign x = sign y) :
    (x ≤ 0 → y ≤ 0) ∧ (0 ≤ x → 0 ≤ y) := by
  rcases lt_trichotomy x 0 with a|a|a <;> rcases lt_trichotomy y 0 with b|b|b <;>
    unfold sign at h <;> split_ifs at h <;> replace h := congrArg Fin.val h <;> norm_num at h <;>
    constructor <;> intro k <;> linarith

/-- Linear constraints corresponding to the guessed sign. -/
def represents (s : Fin 3) (z δ : ℝ) : Prop :=
  (s = 0 ∧ z ≤ -δ) ∨ (s = 1 ∧ z = 0) ∨ (s = 2 ∧ δ ≤ z)

/-- The positive common slack can be bounded by 1. This captures the
strict-inequality step of the NP certificate, independently of any LP solver. -/
theorem slack_iff {I : Type*} [Fintype I] (f : I → ℝ) (s : I → Fin 3) :
    (∀ i, sign (f i) = s i) ↔
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ i, represents (s i) (f i) δ := by
  constructor
  · intro h
    let m (i : I) := if f i = 0 then 1 else |f i|
    let S := insert (1 : ℝ) (Finset.univ.image m)
    have ne : S.Nonempty := Finset.insert_nonempty _ _
    obtain ⟨δ,hδ,hl⟩ := S.exists_min_image id ne
    have pos : 0 < δ := by
      rcases Finset.mem_insert.mp hδ with rfl|hm
      · norm_num
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
      unfold m
      split
      · norm_num
      · exact abs_pos.mpr (by assumption)
    refine ⟨δ,pos,hl 1 (Finset.mem_insert_self _ _),fun i => ?_⟩
    have hi : δ ≤ m i := hl _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem m (Finset.mem_univ i)))
    rw [← h i]
    rcases lt_trichotomy (f i) 0 with he|he|he
    · simp [m, he.ne, abs_of_neg he] at hi
      exact .inl ⟨by simp [sign,he], by linarith⟩
    · exact .inr (.inl ⟨by simp [sign,he],he⟩)
    · simp [m, he.ne', abs_of_pos he] at hi
      exact .inr (.inr ⟨by simp [sign,he.ne',not_lt_of_ge he.le], hi⟩)
  · rintro ⟨δ,hδ,_,hs⟩ i
    rcases hs i with ⟨e,h⟩|⟨e,h⟩|⟨e,h⟩
    · simp [e,sign, show f i < 0 by linarith]
    · simp [e,sign,h]
    · have h' := hδ.trans_le h
      simp [e,sign,h'.ne',not_lt_of_ge h'.le]

structure Data (H T X : Type*) where
  allowed : T → X → Prop
  cost : H → T → X → ℝ
  income : H → T → ℝ
  exhaust : ∀ t x, allowed t x → ∀ h, cost h t x = income h t

namespace Data
variable (D : Data H T X)

def pattern (x : X) (h : H) (i : T) := sign (D.cost h i x - D.income h i)

def pass (x : T → X) := ∀ h, GARP (fun i j => D.cost h i (x j))

theorem transfer {x y : T → X} (hx : ∀ i, D.allowed i (x i)) (hy : ∀ i, D.allowed i (y i))
    (same : ∀ i, D.pattern (x i) = D.pattern (y i)) (h : D.pass x) : D.pass y := by
  intro a s n hs
  have cmp (i j : T) :
      sign (D.cost a i (x j) - D.cost a i (x i)) =
        sign (D.cost a i (y j) - D.cost a i (y i)) := by
    rw [D.exhaust i _ (hx i),D.exhaust i _ (hy i)]
    exact congrFun (congrFun (same j) a) i
  have ox : Path (fun i j => D.cost a i (x j) ≤ D.cost a i (x i)) s n := by
    intro k hk
    exact sub_nonpos.mp ((sign_imp (cmp (s k) (s (k+1))).symm).1 (sub_nonpos.mpr (hs k hk)))
  exact sub_nonneg.mp ((sign_imp (cmp (s n) (s 0))).2 (sub_nonneg.mpr (h a s n ox)))

variable [Fintype H] [Fintype T]

/-- Every attainable sign pattern is represented. The list depends only on
local feasibility and the observable prices and incomes. -/
theorem representatives (t : T) : ∃ C : Finset X,
    (∀ y ∈ C, D.allowed t y) ∧
    ∀ x, D.allowed t x → ∃ y ∈ C, D.pattern x = D.pattern y := by
  let I := {p : H → T → Fin 3 // ∃ x, D.allowed t x ∧ D.pattern x = p}
  have hi (i : I) : ∃ x, D.allowed t x ∧ D.pattern x = i.val := i.property
  choose r hr using hi
  refine ⟨Finset.univ.image r, ?_, ?_⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact (hr i).1
  · intro x hx
    let i : I := ⟨D.pattern x,x,hx,rfl⟩
    exact ⟨r i,Finset.mem_image_of_mem r (Finset.mem_univ i),(hr i).2.symm⟩

theorem proposition7 : ∃ C : T → Finset X,
    (∀ t, ∀ y ∈ C t, D.allowed t y) ∧
    ((∃ x, (∀ t, D.allowed t (x t)) ∧ D.pass x) ↔
      ∃ y, (∀ t, y t ∈ C t) ∧ D.pass y) := by
  choose C hc using D.representatives
  refine ⟨C, fun t => (hc t).1, ?_, ?_⟩
  · rintro ⟨x,hx,h⟩
    choose y hy using fun t => (hc t).2 (x t) (hx t)
    exact ⟨y,fun t => (hy t).1,
      D.transfer hx (fun t => (hc t).1 _ (hy t).1) (fun t => (hy t).2) h⟩
  · rintro ⟨y,hy,h⟩
    exact ⟨y,fun t => (hc t).1 _ (hy t),h⟩

end Data
end Equilibrium.Signs
