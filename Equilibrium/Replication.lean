import Equilibrium.FourGoods

/-!
# Appendix D.2, extension to any number of goods at least four

Replace good 4 by n+1 perfectly substitutable copies with identical prices.
Each copy gets an equal share of the original supply. Arbitrary purchases of
the copies can be pooled again without changing a single cross-expenditure.
-/

namespace Equilibrium.Reductions.D.Replication

noncomputable section
open Finset
variable {V : Type} {R : V → V → Prop} {n : ℕ}

abbrev Goods (n : ℕ) := Fin 3 ⊕ Fin (n+1)
abbrev Basket (n : ℕ) := Goods n → ℝ
abbrev Plan (V : Type) (n : ℕ) := Bool → V → Basket n

theorem dimension (n : ℕ) : Fintype.card (Goods n) = 4+n := by
  simp only [Goods, Fintype.card_sum, Fintype.card_fin]
  omega

def prices (n : ℕ) (p : Bundle) : Basket n
  | .inl i => p i.castSucc
  | .inr _ => p 3

def splitBundle (n : ℕ) (x : Bundle) : Basket n
  | .inl i => x i.castSucc
  | .inr _ => x 3 / ((n:ℝ)+1)

def pool (z : Basket n) : Bundle := fun i =>
  if h : i.val < 3 then z (.inl ⟨i.val,h⟩) else ∑ j : Fin (n+1), z (.inr j)

def supply (M : Market R) (n : ℕ) (t : V) :=
  splitBundle n (fun i => M.Cb t i + M.Db t i)

def bill (M : Market R) (s : V) (z : Basket n) :=
  ∑ i, prices n (M.p s) i * z i

theorem bill_pool (M : Market R) (s : V) (z : Basket n) :
    bill M s z = cost (M.p s) (pool z) := by
  unfold bill
  rw [Fintype.sum_sum_type, Fin.sum_univ_three]
  change _ + (∑ j : Fin (n+1), M.p s 3 * z (.inr j)) = _
  rw [← mul_sum]
  rfl

theorem pool_split (n : ℕ) (x : Bundle) : pool (splitBundle n x) = x := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · change (∑ _j : Fin (n+1), x 3 / ((n:ℝ)+1)) = x 3
    have hn : (n:ℝ)+1 ≠ 0 := by positivity
    simp [mul_div_cancel₀ _ hn]

def BudgetClear (M : Market R) (z : Plan V n) : Prop :=
  (∀ h t i, 0 ≤ z h t i) ∧
  (∀ t i, z false t i + z true t i = supply M n t i) ∧
  ∀ h t, bill M t (z h t) = 1

def ChoiceGARP (M : Market R) (z : Plan V n) : Prop :=
  ∀ h s t, bill M s (z h t) < 1 → ¬ Walk (fun i j => bill M i (z h j) ≤ 1) t s


theorem pooling (M : Market R) (z : Plan V n) (h : BudgetClear M z) :
    Feasible M (fun a t => pool (z a t)) := by
  obtain ⟨hn,hc,hb⟩ := h
  refine ⟨?_,?_,fun a t => (bill_pool M t (z a t)).symm.trans (hb a t)⟩
  · intro a t i
    dsimp only [pool]
    split
    · exact hn _ _ _
    · exact sum_nonneg (fun _ _ => hn _ _ _)
  · intro t i
    have hh := congrFun (pool_split n (fun k => M.Cb t k + M.Db t k)) i
    refine Eq.trans ?_ hh
    change pool (z false t) i + pool (z true t) i = pool (supply M n t) i
    unfold pool
    split
    · exact hc _ _
    · rw [← sum_add_distrib]
      exact sum_congr rfl fun _ _ => hc _ _

theorem splitting (M : Market R) (n : ℕ) (x : Allocation V) (h : Feasible M x) :
    BudgetClear M (fun a t => splitBundle n (x a t)) := by
  obtain ⟨hn,hc,hb⟩ := h
  refine ⟨?_,?_,?_⟩
  · intro a t i
    cases i with
    | inl j => exact hn _ _ _
    | inr j => exact div_nonneg (hn a t 3) (by positivity)
  · intro t i
    cases i with
    | inl j => exact hc _ _
    | inr j => simp only [supply,splitBundle,← add_div,hc t 3]
  · intro a t
    dsimp only
    rw [bill_pool,pool_split,hb]

/-- Every weak and strict affordability comparison is preserved. -/
theorem pooled_garp (M : Market R) (z : Plan V n) :
    ChoiceGARP M z ↔ GARP M (fun a t => pool (z a t)) := by
  simp only [ChoiceGARP,GARP,Weak,bill_pool]
  rfl

/-- The extension preserves both acceptance and rejection at unit incomes. -/
theorem replicate_iff (M : Market R) (n : ℕ) :
    (∃ z : Plan V n, BudgetClear M z ∧ ChoiceGARP M z) ↔
      ∃ x, Feasible M x ∧ GARP M x := by
  constructor
  · rintro ⟨z,hz,hg⟩
    exact ⟨_,pooling M z hz,(pooled_garp M z).mp hg⟩
  · rintro ⟨x,hx,hg⟩
    refine ⟨_,splitting M n x hx,(pooled_garp _ _).mpr ?_⟩
    simpa only [pool_split] using hg

theorem prices_positive (A : Rankings V) (n : ℕ) (t : V) (i : Goods n) :
    0 < prices n (A.economy.p t) i := by
  cases i with
  | inl j => exact A.positive t j.castSucc
  | inr j => exact A.positive t 3

theorem supply_positive (A : Rankings V) (n : ℕ) (t : V) (i : Goods n) :
    0 < supply A.economy n t i := by
  cases i with
  | inl j =>
    have h : 0 < A.economy.Cb t j.castSucc := by
      fin_cases j <;> change 0 < (1000:ℝ)^_ <;> positivity
    exact add_pos_of_pos_of_nonneg h (A.economy.d_nonneg t _)
  | inr j =>
    obtain ⟨a,b⟩ := A.z_bounds t
    have h : 0 < A.economy.Db t 3 :=
      div_pos one_pos (show 0 < 1 - A.z t ^ 2 by nlinarith)
    exact div_pos (add_pos_of_nonneg_of_pos (A.economy.c_nonneg t 3) h) (by positivity)

/-- Explicit dimension, strict positivity, and preservation of rationalizability. -/
theorem all_dimensions (A : Rankings V) (L : ℕ) (hL : 4 ≤ L) :
    Fintype.card (Goods (L-4)) = L ∧
      (∀ t i, 0 < prices (L-4) (A.economy.p t) i) ∧
      (∀ t i, 0 < supply A.economy (L-4) t i) ∧
      ((∃ z : Plan V (L-4), BudgetClear A.economy z ∧ ChoiceGARP A.economy z) ↔
        ∃ x, Feasible A.economy x ∧ GARP A.economy x) :=
  ⟨by rw [dimension]; omega, prices_positive A _, supply_positive A _, replicate_iff A.economy _⟩

end
end Equilibrium.Reductions.D.Replication
