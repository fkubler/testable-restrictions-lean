import Equilibrium.TwoDates
import Equilibrium.BeliefsLP

/-! Three small tests and a consequence of the sharpness construction.
In each test the data include the two market value identities. -/
noncomputable section
namespace Equilibrium.Applications
open TwoDates

/-- The example in Section 3.1. The first intersection has a negative
second coordinate. The economic test still passes. -/
def paperSample : Data :=
  ⟨1,2,4,3,4,2,1,3,6,7,by norm_num,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num⟩

theorem paper_passes : paperSample.market.equilibrium := by
  apply (paperSample.theorem1_utility (by norm_num [Data.Positive,paperSample])).mpr
  left
  left
  norm_num [Data.a,Data.c,alpha,paperSample,max_def]

/-- At the intersection the first agent may buy the same bundle twice.
Strict WARE fails, yet both the graph and the utility test accept. -/
def tie : Data :=
  ⟨1,2,2,3,7/2,2,4,6,1,3,by norm_num,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num⟩

theorem tie_result : ¬ Rationalizes WARE tie ∧
    tie.market.lines.graph.accepts ∧ tie.market.equilibrium := by
  have pos : tie.Positive := by norm_num [Data.Positive,tie]
  rw [(tie.theorem1 pos).1,tie.market.theorem2,tie.theorem1_utility pos]
  norm_num [Four,Extra,Data.a,Data.b,Data.c,Data.d,alpha,beta,tie,max_def,min_def]

/-- Here both consumers are blocked. -/
def blocked : Data :=
  ⟨1,2,1,7,5,2,4,6,4,6,by norm_num,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num⟩

theorem blocked_rejected : ¬ blocked.market.lines.graph.accepts := by
  rw [blocked.market.theorem2,blocked.theorem1_utility (by norm_num [Data.Positive,blocked])]
  norm_num [Four,Extra,Data.a,Data.b,Data.c,Data.d,alpha,beta,blocked,max_def,min_def]

open CommonBeliefs

/-- For any fixed beliefs, there is a failing n-date sample for which
every subsample of cardinality at most the population is rationalizable.
Take H = Bool, n = 3 to obtain the pair versus triple distinction. -/
theorem subsamples {H S : Type} [Fintype H] [Fintype S] {n : ℕ}
    (hne : 0 < Fintype.card H) (hlt : Fintype.card H < n)
    {e m c : S} (hem : e ≠ m) (hec : e ≠ c) (hmc : m ≠ c)
    {π : S → ℝ} (hπ : ∀ i, 0 < π i) :
    ∃ (p : S → ℝ) (w : Fin n → S → ℝ),
      (∀ i, 0 < p i) ∧ (∀ t i, 0 < w t i) ∧
      (∀ k ≤ Fintype.card H, ∀ f : Fin k → Fin n,
        Rational H (fun _ => p) π (fun t => w (f t))) ∧
      ¬ Rational H (fun _ => p) π w := by
  obtain ⟨p,w,hp,hw,ho,fail⟩ := theorem8_sharp_eu hne hlt hem hec hmc hπ
  refine ⟨p,w,hp,hw,?_,fail⟩
  intro k hk f
  apply (theorem8_suff_eu (by simpa using hk : Fintype.card (Fin k) ≤ Fintype.card H)
    (fun _ => hp) hπ (fun t i => (hw (f t) i).le)).mpr
  exact fun t => ho (f t)

end Equilibrium.Applications
