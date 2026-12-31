import Equilibrium.ExtraAgents

/-!
# The unrestricted preference class in the three-consumer reduction

The construction in Appendix J gives a second route to the hardness part
of Theorem 4, using relative prices 2 and 10. For every finite number of
additional people, the positive integer data are the same in both directions.
A satisfying assignment yields a common index, hence continuous, strictly
increasing, concave preferences. Conversely, arbitrary agent-specific
preferences in this class still imply satisfiability.
-/

namespace Equilibrium.ThreeAgents.Expanded
noncomputable section
open Equilibrium.CommonBeliefs
open Set (Ici)

/-- The general utility hypothesis in Section 2 on the nonnegative orthant. -/
def Regular (U : Bundle → ℝ) : Prop :=
  ContinuousOn U (Ici 0) ∧ StrictMonoOn U (Ici 0) ∧ ConcaveOn ℝ (Ici 0) U

theorem pooled_regular {u : ℝ → ℝ} (hu : Bernoulli u) :
    Regular (fun x => u (x false) + u (x true)) := by
  have hc (g : Bool) : ContinuousOn (fun x : Bundle => u (x g)) (Ici 0) :=
    hu.1.comp (continuous_apply g).continuousOn (fun _ hx => hx g)
  refine ⟨(hc false).add (hc true),?_,?_,?_⟩
  · intro x hx y hy hxy
    have le (g : Bool) := hu.2.1.monotoneOn (hx g) (hy g) (hxy.le g)
    rcases (hxy.le false).lt_or_eq with h|h
    · exact add_lt_add_of_lt_of_le (hu.2.1 (hx false) (hy false) h) (le true)
    · have h' : x true < y true := lt_of_le_of_ne (hxy.le true) (by
        intro e
        apply hxy.ne
        funext g
        cases g
        · exact h
        · exact e)
      exact add_lt_add_of_le_of_lt (le false) (hu.2.1 (hx true) (hy true) h')
  · intro x hx y hy a b ha hb _ g
    exact add_nonneg (mul_nonneg ha (hx g)) (mul_nonneg hb (hy g))
  · intro x hx y hy a b ha hb hab
    have p := hu.2.2.concaveOn.2 (hx false) (hy false) ha hb hab
    have q := hu.2.2.concaveOn.2 (hx true) (hy true) ha hb hab
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at p q ⊢
    linarith only [p,q]

/-- At these prices and incomes, existence of strictly monotone continuous
concave utility maximizers is equivalent to satisfiability. -/
theorem integer_regular {X C : Type} [Fintype X] [Fintype C]
    (F : Formula X C) (E : Type) [Fintype E] :
    Satisfiable F ↔ ∃ U, (∀ h, Regular (U h)) ∧ AtScale F code E (scale E) U := by
  constructor
  · intro h
    obtain ⟨u,hu,ok⟩ := (integer_common F E).mp h
    exact ⟨common E u,fun _ => pooled_regular hu,ok⟩
  · rintro ⟨U,_,ok⟩
    exact integer_recover F E ok

theorem two_price_vectors {X C : Type} (t : Date X C) : q t = 2 ∨ q t = 10 := by
  unfold q
  split <;> simp

end
end Equilibrium.ThreeAgents.Expanded

