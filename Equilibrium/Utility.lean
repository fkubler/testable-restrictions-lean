import Equilibrium.Projection
import Equilibrium.FourGoodsSAT

/-! Relate the nonempty walks used in the coloring constructions to ordinary
GARP and to utility maximization in any finite commodity space. -/

noncomputable section
namespace Equilibrium.Reductions

open Projection
variable {V I : Type}

theorem walk_iff [Fintype V] (c : V → V → ℝ) :
    Equilibrium.GARP c ↔
      ∀ s t, c s t < c s s → ¬ Walk (fun a b => c a b ≤ c a a) t s := by
  constructor
  · intro h s t hs w
    obtain ⟨v,l,pos,ineq⟩ := (garp_iff_afriat _).mp h
    have weak (a b) (e : c a b ≤ c a a) : v b ≤ v a :=
      (ineq a b).trans (add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos (pos a).le (sub_nonpos.mpr e)))
    have via (a b) (p : Walk (fun i j => c i j ≤ c i i) a b) : v b ≤ v a := by
      induction p with
      | one e => exact weak _ _ e
      | more e _ ih => exact ih.trans (weak _ _ e)
    exact not_lt_of_ge (via _ _ w) ((ineq s t).trans_lt
      (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (pos s) (sub_neg.mpr hs))))
  · intro h s n hs
    apply le_of_not_gt
    intro ht
    apply h _ _ ht
    have reach (k : ℕ) (hk : k ≤ n) :
        Walk (fun i j => c i j ≤ c i i) (s k) (s n) := by
      induction hk using Nat.decreasingInduction with
      | self => exact .one le_rfl
      | of_succ k hk ih => exact .more (hs k hk) ih
    exact reach 0 (Nat.zero_le _)

variable [Fintype I]

theorem dot_strict {p : I → ℝ} (hp : ∀ i, 0 < p i) : StrictMono (dot p) := by
  intro x y h
  have he : ∃ i, x i < y i := by
    by_contra! hle
    exact h.2 hle
  obtain ⟨i,hi⟩ := he
  exact Finset.sum_lt_sum (s := Finset.univ)
    (f := fun j => p j * x j) (g := fun j => p j * y j)
    (fun j _ => mul_le_mul_of_nonneg_left (h.le j) (hp j).le)
    ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left hi (hp i)⟩

def vectorBudgets [Nonempty I] (p : V → I → ℝ) (hp : ∀ t i, 0 < p t i) :
    Budgets V (I → ℝ) where
  domain := Set.Ici 0
  mix a x y := a • x + (1-a) • y
  cost i := dot (p i)
  cont i := cont _
  mono i := (dot_strict (hp i)).strictMonoOn _
  linear := by intros; simp only [map_add,map_smul,smul_eq_mul]
  slack := by
    intro t x y hx h
    let e : I → ℝ := fun _ => 1
    have pos : 0 < dot (p t) e := Finset.sum_pos
      (s := Finset.univ) (f := fun i => p t i * e i)
      (fun i _ => mul_pos (hp t i) one_pos) Finset.univ_nonempty
    let a := (dot (p t) y - dot (p t) x) / dot (p t) e
    have ha : 0 < a := div_pos (sub_pos.mpr h) pos
    have inc (i : I) : x i < (x + a • e) i := by
      change x i < x i + a * 1
      simpa using ha
    refine ⟨x + a • e, fun i => (hx i).trans (inc i).le,
      ⟨fun i => (inc i).le,fun he => not_le_of_gt (inc (Classical.arbitrary I))
        (he (Classical.arbitrary I))⟩, ?_⟩
    rw [map_add,map_smul,smul_eq_mul,show a * dot (p t) e =
      dot (p t) y - dot (p t) x from div_mul_cancel₀ _ pos.ne']
    exact le_of_eq (by ring)

theorem unit_iff [Fintype V] [Nonempty V] [Nonempty I] (p x : V → I → ℝ)
    (hp : ∀ t i, 0 < p t i) (hx : ∀ t i, 0 ≤ x t i)
    (bill : ∀ t, dot (p t) (x t) = 1) :
    (vectorBudgets p hp).Rational x ↔
      ∀ s t, dot (p s) (x t) < 1 → ¬ Walk (fun i j => dot (p i) (x j) ≤ 1) t s := by
  rw [rational_iff_garp _ _ hx, walk_iff]
  change (∀ s t, dot (p s) (x t) < dot (p s) (x s) →
    ¬ Walk (fun i j => dot (p i) (x j) ≤ dot (p i) (x i)) t s) ↔ _
  simp only [bill]

end Equilibrium.Reductions

namespace Equilibrium.Projection.Data
open Equilibrium.Reductions

variable {V I : Type} [Fintype I] [Fintype V] [Nonempty I] [Nonempty V]

/-- Proposition 1 in utility form for normalized prices on a line.
The second consumer receives the entire residual supply. -/
theorem proposition1_utility (D : Data V I) (hp : ∀ t i, 0 < D.p t i) :
    ∃ lo hi : V → ℝ, (∀ t, lo t ≤ hi t) ∧
      (∀ t z, (lo t ≤ z ∧ z ≤ hi t) ↔
        ∃ x ∈ box (D.p t) (D.w t) (D.A t), dot D.v x = z) ∧
      ((D.lines lo hi).graph.accepts ↔
        ∃ x : V → I → ℝ, (∀ t, x t ∈ box (D.p t) (D.w t) (D.A t)) ∧
          (vectorBudgets D.p hp).Rational x ∧
          (vectorBudgets D.p hp).Rational (fun t => D.w t - x t)) := by
  obtain ⟨lo,hi,hb,range,e⟩ := D.proposition1
  refine ⟨lo,hi,hb,range, e.trans ?_⟩
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  rw [rational_iff_garp _ _ (fun t => (hx t).1.1),
      rational_iff_garp (vectorBudgets D.p hp) (fun t => D.w t - x t) (fun t i => sub_nonneg.mpr ((hx t).1.2 i))]
  rfl

end Equilibrium.Projection.Data
