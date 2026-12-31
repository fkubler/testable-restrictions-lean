import Equilibrium.Supporting

/-!
# Unknown probabilities (Section 6.11)

The observable order can be tested by one system of weak linear inequalities
with a positive common slack. The test is exact in the two regimes proved in
Theorems 7 and 8. Proposition 4 supplies the converse in other dimensions.
Freely varying probabilities always permit optimal equal sharing.
-/

namespace Equilibrium.CommonBeliefs

noncomputable section

open Finset
variable {T S H : Type*}

/-- One fixed, unknown probability vector must rationalize the entire sample. -/
def Unknown (H : Type*) [Fintype H] [Fintype S] (p w : T → S → ℝ) : Prop :=
  ∃ π : S → ℝ, (∀ i, 0 < π i) ∧ (∑ i, π i) = 1 ∧ Rational H p π w

/-- Feasibility with positive objective value in the bounded-slack LP.
All comparisons in the constraints have observable antecedents. -/
def OrderLP [Fintype S] (p w : T → S → ℝ) : Prop :=
  ∃ (π : S → ℝ) (δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧ (∀ i, δ ≤ π i) ∧
    (∑ i, π i) = 1 ∧
    ∀ t i j, w t j < w t i → p t i * π j + δ ≤ p t j * π i

/-- Equivalence of the order test and the LP, for every population size.
Minimizing over a set containing 1 also handles empty comparison sets. -/
theorem orderLP_iff [Fintype T] [Fintype S] {p w : T → S → ℝ} :
    OrderLP p w ↔ ∃ π : S → ℝ, (∀ i, 0 < π i) ∧
      (∑ i, π i) = 1 ∧ Ordered (adjusted p π) w := by
  classical
  constructor
  · rintro ⟨π,δ,hd,_,hπ,hs,h⟩
    have hh (i) := lt_of_lt_of_le hd (hπ i)
    refine ⟨π,hh,hs,fun t i j hij => ?_⟩
    exact (div_lt_div_iff₀ (hh i) (hh j)).mpr (by linarith [h t i j hij])
  rintro ⟨π,hπ,hs,ho⟩
  let triples := (univ : Finset (T × S × S)).filter
    (fun a => w a.1 a.2.2 < w a.1 a.2.1)
  let d (a : T × S × S) := p a.1 a.2.2 * π a.2.1 - p a.1 a.2.1 * π a.2.2
  let s := insert 1 (univ.image π ∪ triples.image d)
  have hn : s.Nonempty := ⟨1,mem_insert_self _ _⟩
  have pos : ∀ x ∈ s, 0 < x := by
    intro x hx
    rcases mem_insert.mp hx with h|h
    · exact zero_lt_one.trans_eq h.symm
    rcases mem_union.mp h with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact hπ i
    · obtain ⟨⟨t,i,j⟩,ht,rfl⟩ := mem_image.mp h
      exact sub_pos.mpr ((div_lt_div_iff₀ (hπ i) (hπ j)).mp (ho t i j (mem_filter.mp ht).2))
  refine ⟨π, s.min' hn, pos _ (min'_mem _ _), min'_le s _ (mem_insert_self _ _),
    fun i => min'_le s _ (mem_insert_of_mem (mem_union_left _
      (mem_image.mpr ⟨i, mem_univ i, rfl⟩))),hs, ?_⟩
  intro t i j h
  have hd : s.min' hn ≤ d (t,i,j) := min'_le s _ (mem_insert_of_mem (mem_union_right _
    (mem_image.mpr ⟨(t,i,j),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)))
  exact (add_comm _ _).trans_le (le_sub_iff_add_le.mp hd)

/-- The LP is necessary for arbitrary dimensions. -/
theorem unknown_requires_order [Fintype H] [Fintype T] [Fintype S] {p w : T → S → ℝ}
    (hp : ∀ t i, 0 < p t i) (h : Unknown H p w) : OrderLP p w := by
  obtain ⟨π,hπ,hs,hf⟩ := h
  exact orderLP_iff.mpr ⟨π,hπ,hs, order_necessary ((rational_iff hp hπ).mp hf)⟩

/-- Section 6.11, two states with at least two people. -/
theorem unknown_two [Fintype H] [Fintype T] {p w : T → Bool → ℝ}
    (hH : 2 ≤ Fintype.card H) (hp : ∀ t i, 0 < p t i) (hw : ∀ t i, 0 ≤ w t i) :
    Unknown H p w ↔ OrderLP p w := by
  refine ⟨unknown_requires_order hp, fun h => ?_⟩
  obtain ⟨π,hπ,hs,ho⟩ := orderLP_iff.mp h
  exact ⟨π,hπ,hs, (theorem7_eu hH hp hπ hw).mpr ho⟩

/-- Section 6.11, at least as many people as observations. -/
theorem unknown_many [Fintype H] [Fintype T] [Fintype S] {p w : T → S → ℝ}
    (hH : Fintype.card T ≤ Fintype.card H)
    (hp : ∀ t i, 0 < p t i) (hw : ∀ t i, 0 ≤ w t i) :
    Unknown H p w ↔ OrderLP p w := by
  refine ⟨unknown_requires_order hp, fun h => ?_⟩
  obtain ⟨π,hπ,hs,ho⟩ := orderLP_iff.mp h
  exact ⟨π,hπ,hs, (theorem8_suff_eu hH hp hπ hw).mpr ho⟩

/-- In every remaining dimension with at least three states and fewer people
than dates, the LP can accept samples rejected by the full economic model. -/
theorem unknown_counterexample [Fintype H] [Fintype S] {n : ℕ}
    (hne : 0 < Fintype.card H) (hlt : Fintype.card H < n)
    {a b c : S} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ (p w : Fin n → S → ℝ), (∀ t i, 0 < p t i) ∧ (∀ t i, 0 < w t i) ∧
      OrderLP p w ∧ ¬ Unknown H p w := by
  obtain ⟨p,w,hp,hw,ho,hn⟩ := proposition4_eu hne hlt hab hac hbc
  have hnS : (0:ℝ) < Fintype.card S := by
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty S from ⟨a⟩)
  let z : ℝ := 1 / Fintype.card S
  have hz : 0 < z := one_div_pos.mpr hnS
  refine ⟨p,w,hp,hw,orderLP_iff.mpr ⟨fun _ => z,fun _ => hz,?_,ho z hz⟩,?_⟩
  · simp [z, hnS.ne']
  · rintro ⟨π,hπ,_,h⟩
    exact hn π hπ h

/-- With freely varying common beliefs any nonnegative observations pass.
In fact all agents may use the same fixed strictly concave index. Their
bundles are equal shares and their incomes are the costs of these shares. -/
theorem flexible [Fintype H] [Nonempty H] [Fintype T] [Fintype S] [Nonempty S]
    {p w : T → S → ℝ} (hp : ∀ t i, 0 < p t i) (hw : ∀ t i, 0 ≤ w t i) :
    ∃ (π : T → S → ℝ) (x : H → T → S → ℝ) (u : ℝ → ℝ),
      (∀ t i, 0 < π t i) ∧ (∀ t, ∑ i, π t i = 1) ∧
      (∀ a t i, 0 ≤ x a t i) ∧ (∀ t i, ∑ a, x a t i = w t i) ∧
      Bernoulli u ∧ ∀ a t, Optimal (p t) (π t) (x a t) (fun _ => u) := by
  have hn : (0:ℝ) < Fintype.card H := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card H)
  let y (t : T) (i : S) := w t i / (Fintype.card H : ℝ)
  let weight (t : T) (i : S) := p t i * (1 + y t i)
  let C (t : T) := ∑ i, weight t i
  let π (t : T) (i : S) := weight t i / C t
  have hy (t i) : 0 ≤ y t i := div_nonneg (hw t i) hn.le
  have h1 (t i) : 0 < 1 + y t i := add_pos_of_pos_of_nonneg zero_lt_one (hy t i)
  have hwgt (t i) : 0 < weight t i := mul_pos (hp t i) (h1 t i)
  have hC (t) : 0 < C t := sum_pos (fun i _ => hwgt t i) univ_nonempty
  have hπ (t i) : 0 < π t i := div_pos (hwgt t i) (hC t)
  have heq (t i) : 1 / C t * (p t i / π t i) = 1 / (1 + y t i) := by
    have h := (hp t i).ne'
    have h' := (hC t).ne'
    have h'' := (h1 t i).ne'
    unfold π weight
    field_simp
  have hs : Supported (fun t i => p t i / π t i) y := by
    refine ⟨fun t => 1 / C t, fun t => one_div_pos.mpr (hC t), ?_⟩
    intro t i r j h
    dsimp only
    rw [heq,heq]
    exact div_lt_div_of_pos_left zero_lt_one (h1 r j) (add_lt_add_left h _)
  obtain ⟨u,hu,hopt⟩ := eu_suff hp hπ hy hs
  refine ⟨π,fun _ => y,u,hπ,?_,fun _ => hy,?_,hu,fun _ => hopt⟩
  · intro t
    unfold π
    rw [← sum_div]
    exact div_self (hC t).ne'
  · intro t i
    simp [y, mul_div_cancel₀ _ hn.ne']

end
end Equilibrium.CommonBeliefs
