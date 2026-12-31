import Equilibrium.Supporting

/-!
# Multiplicative difference constraints (Section 6.1 and Appendix O.2)

A direct proof by eliminating one vertex at a time. In the strict case every
positive-length closed walk must have product below one. In the weak case the
threshold is inclusive. Parallel observations are represented by their largest
ratio. A missing edge has weight zero, so it never obstructs feasibility.
-/

namespace Equilibrium.WeightGraph

noncomputable section
open Finset
open Equilibrium.CommonBeliefs

variable {V S : Type*}

/-- Choose strict (true) or weak (false) inequalities. -/
def Bound (strict : Bool) (x y : ℝ) : Prop := x ≤ y ∧ (strict = true → x < y)

@[simp] theorem bound_strict {x y : ℝ} : Bound true x y ↔ x < y :=
  ⟨fun h => h.2 rfl, fun h => ⟨h.le, fun _ => h⟩⟩

@[simp] theorem bound_weak {x y : ℝ} : Bound false x y ↔ x ≤ y :=
  ⟨fun h => h.1, fun h => ⟨h,by simp⟩⟩

variable {mode : Bool} {x y z : ℝ}

private theorem from_lt (h : x < y) : Bound mode x y := ⟨h.le, fun _ => h⟩

private theorem left_le (h : x ≤ y) (g : Bound mode y z) : Bound mode x z :=
  ⟨h.trans g.1, fun e => lt_of_le_of_lt h (g.2 e)⟩

private theorem right_le (h : Bound mode x y) (g : y ≤ z) : Bound mode x z :=
  ⟨h.1.trans g, fun e => lt_of_lt_of_le (h.2 e) g⟩

private theorem bound_div (hz : 0 < z) :
    Bound mode x (y / z) ↔ Bound mode (x*z) y := by
  cases mode <;> simp [lt_div_iff₀ hz, le_div_iff₀ hz]

/-- Every walk has at least one edge. Loops are included. -/
inductive Walk (w : V → V → ℝ) : V → V → ℝ → Prop
  | edge (i j : V) : Walk w i j (w i j)
  | join {i j k : V} {a b : ℝ} :
      Walk w i j a → Walk w j k b → Walk w i k (a*b)

/-- The closed walk criterion. -/
def Cycles (mode : Bool) (w : V → V → ℝ) : Prop :=
  ∀ i r, Walk w i i r → Bound mode r 1

/-- A positive potential assigning a consistent multiplier to every date. -/
def Potential (mode : Bool) (w : V → V → ℝ) : Prop :=
  ∃ μ : V → ℝ, (∀ i, 0 < μ i) ∧ ∀ i j, Bound mode (μ i * w i j) (μ j)

variable {w : V → V → ℝ}

private theorem Walk.nonneg (hw : ∀ i j, 0 ≤ w i j) {i j : V} {r : ℝ}
    (h : Walk w i j r) : 0 ≤ r := by
  induction h with
  | edge i j => exact hw i j
  | join _ _ ha hb => exact mul_nonneg ha hb

private theorem along (hw : ∀ i j, 0 ≤ w i j) {μ : V → ℝ}
    (hm : ∀ i j, Bound mode (μ i * w i j) (μ j))
    {i j : V} {r : ℝ} (h : Walk w i j r) : Bound mode (μ i * r) (μ j) := by
  induction h with
  | edge i j => exact hm i j
  | join _ h2 ha hb =>
    rw [← mul_assoc]
    exact left_le (mul_le_mul_of_nonneg_right ha.1 (h2.nonneg hw)) hb

private def bypass (w : V → V → ℝ) (v i j : V) := max (w i j) (w i v * w v j)

private theorem expand {v i j : V} {r : ℝ} (h : Walk (bypass w v) i j r) :
    Walk w i j r := by
  induction h with
  | edge i j =>
    unfold bypass
    rcases le_total (w i j) (w i v * w v j) with hl | hr
    · rw [max_eq_right hl]
      exact .join (.edge _ _) (.edge _ _)
    · rw [max_eq_left hr]
      exact .edge _ _
  | join _ _ a b => exact .join a b

private theorem interpolate_bounds (A B : Finset ℝ)
    (hB : ∀ y ∈ B, 0 < y)
    (h : ∀ x ∈ A, ∀ y ∈ B, Bound mode x y) :
    ∃ c : ℝ, 0 < c ∧ (∀ x ∈ A, Bound mode x c) ∧ (∀ y ∈ B, Bound mode c y) := by
  classical
  let L := insert 0 A
  have hn : L.Nonempty := ⟨0,mem_insert_self _ _⟩
  let l := L.max' hn
  have lm : l ∈ L := max'_mem _ _
  have l0 : 0 ≤ l := le_max' L _ (mem_insert_self _ _)
  have hl (x) (hx : x ∈ A) : x ≤ l := le_max' L x (mem_insert_of_mem hx)
  by_cases hb : B.Nonempty
  · let u := B.min' hb
    have hu : u ∈ B := min'_mem B hb
    have up := hB u hu
    have gap : Bound mode l u := by
      rcases mem_insert.mp lm with he | he
      · rw [he]; exact from_lt up
      · exact h l he u hu
    have hc : Bound mode l ((l+u)/2) ∧ Bound mode ((l+u)/2) u := by
      rcases gap with ⟨a,b⟩
      exact ⟨⟨by linarith,fun e => by linarith [b e]⟩,
        ⟨by linarith,fun e => by linarith [b e]⟩⟩
    exact ⟨(l+u)/2,by linarith,fun x hx => left_le (hl x hx) hc.1,
      fun y hy => right_le hc.2 (min'_le B y hy)⟩
  · exact ⟨l+1,by linarith,fun x hx => from_lt (lt_of_le_of_lt (hl x hx) (lt_add_one _)),
      fun y hy => (hb ⟨y,hy⟩).elim⟩


private theorem solve (s : Finset V) :
    ∀ w : V → V → ℝ, (∀ i j, 0 ≤ w i j) → Cycles mode w →
    ∃ μ : V → ℝ, (∀ i, 0 < μ i) ∧
      ∀ i ∈ s, ∀ j ∈ s, Bound mode (μ i * w i j) (μ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun _ _ _ => ⟨fun _ => 1, fun _ => zero_lt_one, by simp⟩
  | @insert v s hvs ih =>
    intro w hw hc
    obtain ⟨μ, hpos, hm⟩ := ih (bypass w v)
      (fun i j => le_trans (hw i j) (le_max_left _ _))
      (fun i r p => hc i r (expand p))
    let A := s.image (fun i => μ i * w i v)
    let B := (s.filter (fun j => 0 < w v j)).image (fun j => μ j / w v j)
    have hB (y) (hy : y ∈ B) : 0 < y := by
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      exact div_pos (hpos j) (mem_filter.mp hj).2
    have gap (x) (hx : x ∈ A) (y) (hy : y ∈ B) : Bound mode x y := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      obtain ⟨hjs,hjpos⟩ := mem_filter.mp hj
      rw [bound_div hjpos, mul_assoc]
      exact left_le (mul_le_mul_of_nonneg_left (le_max_right _ _) (hpos i).le)
        (hm i hi j hjs)
    obtain ⟨c,hc0,lo,up⟩ := interpolate_bounds A B hB gap
    refine ⟨fun i => if i = v then c else μ i, fun i => ?_, ?_⟩
    · dsimp only; split <;> first | exact hc0 | exact hpos i
    intro i hi j hj
    dsimp only
    have ne (k) (hk : k ∈ s) : k ≠ v := fun h => hvs (h ▸ hk)
    rcases mem_insert.mp hi with hi|hi <;> rcases mem_insert.mp hj with hj|hj
    · subst i; subst j
      simp only [if_true]
      have h := hc v _ (.edge v v)
      exact ⟨by simpa using mul_le_mul_of_nonneg_left h.1 hc0.le,
        fun e => by simpa using mul_lt_mul_of_pos_left (h.2 e) hc0⟩
    · subst i
      rw [if_pos rfl, if_neg (ne j hj)]
      rcases (hw v j).eq_or_lt with he|hl
      · rw [← he,mul_zero]
        exact from_lt (hpos j)
      · exact (bound_div hl).mp (up _ (mem_image.mpr
          ⟨j,mem_filter.mpr ⟨hj,hl⟩,rfl⟩))
    · subst j
      rw [if_neg (ne i hi), if_pos rfl]
      exact lo _ (mem_image.mpr ⟨i,hi,rfl⟩)
    · rw [if_neg (ne i hi), if_neg (ne j hj)]
      exact left_le (mul_le_mul_of_nonneg_left (le_max_left _ _) (hpos i).le)
        (hm i hi j hj)

/-- The product criterion, with either strict or weak comparisons. -/
theorem potential_iff [Fintype V] (hw : ∀ i j, 0 ≤ w i j) :
    Potential mode w ↔ Cycles mode w := by
  constructor
  · rintro ⟨μ,hp,hm⟩ i r p
    have h := along hw hm p
    exact ⟨le_of_mul_le_mul_left (by simpa using h.1) (hp i),
      fun e => lt_of_mul_lt_mul_left (by simpa using h.2 e) (hp i).le⟩
  · intro hc
    obtain ⟨μ,hp,hm⟩ := solve univ w hw hc
    exact ⟨μ,hp,fun i j => hm i (mem_univ i) j (mem_univ j)⟩


/-! ## Compressing parallel comparisons -/

variable {A : Type*} [Fintype A]

private def weights (valid : V → V → A → Prop) (r : V → V → A → ℝ)
    (i j : V) : Finset ℝ := by
  classical
  exact insert 0 ((univ.filter (valid i j)).image (r i j))

/-- The largest ratio at the given date pair, or zero when absent. -/
def largest (valid : V → V → A → Prop) (r : V → V → A → ℝ)
    (i j : V) : ℝ := by
  classical
  exact (weights valid r i j).max' ⟨0,mem_insert_self _ _⟩

private theorem max_nonneg (valid : V → V → A → Prop) (r : V → V → A → ℝ)
    (i j : V) : 0 ≤ largest valid r i j := by
  classical
  exact le_max' (weights valid r i j) _ (mem_insert_self _ _)

theorem attained (valid : V → V → A → Prop) (r : V → V → A → ℝ)
    (i j : V) : largest valid r i j = 0 ∨
      ∃ a, valid i j a ∧ r i j a = largest valid r i j := by
  classical
  have hm : largest valid r i j ∈ weights valid r i j := max'_mem _ _
  unfold weights at hm
  rcases mem_insert.mp hm with h | h
  · exact Or.inl h
  obtain ⟨a,ha,he⟩ := mem_image.mp h
  exact Or.inr ⟨a,(mem_filter.mp ha).2,he⟩

/-- Keeping the largest ratio for a pair of dates preserves all constraints. -/
theorem compress [Fintype V] (valid : V → V → A → Prop) (r : V → V → A → ℝ) :
    Cycles mode (largest valid r) ↔
      ∃ μ : V → ℝ, (∀ i, 0 < μ i) ∧
        ∀ i j a, valid i j a → Bound mode (μ i * r i j a) (μ j) := by
  classical
  rw [← potential_iff (max_nonneg valid r)]
  constructor
  · rintro ⟨μ,hp,hm⟩
    refine ⟨μ,hp, fun i j a ha => left_le (mul_le_mul_of_nonneg_left ?_ (hp i).le) (hm i j)⟩
    exact le_max' (weights valid r i j) _ (mem_insert_of_mem
      (mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩))
  · rintro ⟨μ,hp,hm⟩
    refine ⟨μ,hp,fun i j => ?_⟩
    rcases attained valid r i j with h | ⟨a,ha,h⟩
    · rw [h,mul_zero]
      exact from_lt (hp j)
    · rw [← h]
      exact hm i j a ha

/-- Equation (7) for any specified family of admissible state comparisons. -/
theorem ratio_test [Fintype V] [Fintype S] (ρ x : V → S → ℝ)
    (hp : ∀ t i, 0 < ρ t i) (permit : S → S → Prop) :
    Cycles mode (largest (fun t u (a : S × S) => permit a.1 a.2 ∧ x u a.2 < x t a.1)
      (fun t u a => ρ t a.1 / ρ u a.2)) ↔
    ∃ μ : V → ℝ, (∀ t, 0 < μ t) ∧ ∀ t i u j, permit i j → x u j < x t i →
      Bound mode (μ t * ρ t i) (μ u * ρ u j) := by
  rw [compress]
  have alg (m n a b : ℝ) (h : 0 < b) :
      Bound mode (m * (a / b)) n ↔ Bound mode (m*a) (n*b) := by
    rw [← mul_div_assoc]
    cases mode <;> simp [div_lt_iff₀ h, div_le_iff₀ h]
  constructor
  · rintro ⟨μ,hμ,h⟩
    exact ⟨μ,hμ,fun t i u j p q => (alg _ _ _ _ (hp u j)).mp (h t u (i,j) ⟨p,q⟩)⟩
  · rintro ⟨μ,hμ,h⟩
    exact ⟨μ,hμ,fun t u a ha =>
      (alg _ _ _ _ (hp u a.2)).mpr (h t a.1 u a.2 ha.1 ha.2)⟩

/-- Section 6.1, strict expected utility for observed choices. -/
theorem graph_eu [Fintype V] [Fintype S] {p π x : V → S → ℝ}
    (hp : ∀ t i, 0 < p t i) (hπ : ∀ t i, 0 < π t i) (hx : ∀ t i, 0 ≤ x t i) :
    Cycles true (largest (fun t u (a : S × S) => x u a.2 < x t a.1)
      (fun t u a => (p t a.1 / π t a.1) / (p u a.2 / π u a.2))) ↔
    ∃ f : ℝ → ℝ, Bernoulli f ∧ ∀ t, Optimal (p t) (π t) (x t) (fun _ => f) := by
  rw [← lemma1_eu hp hπ hx]
  simpa only [true_and, true_implies, bound_strict, Supported] using
    (ratio_test (mode := true) (fun t i => p t i / π t i) x
      (fun t i => div_pos (hp t i) (hπ t i)) (fun _ _ => True))

/-- Section 6.1, weak expected utility for observed choices. -/
theorem graph_eu_weak [Fintype V] [Fintype S] {p π x : V → S → ℝ}
    (hp : ∀ t i, 0 < p t i) (hπ : ∀ t i, 0 < π t i) (hx : ∀ t i, 0 ≤ x t i) :
    Cycles false (largest (fun t u (a : S × S) => x u a.2 < x t a.1)
      (fun t u a => (p t a.1 / π t a.1) / (p u a.2 / π u a.2))) ↔
    ∃ f : ℝ → ℝ, IncreasingConcave f ∧ ∀ t, Optimal (p t) (π t) (x t) (fun _ => f) := by
  rw [← lemma1_eu_weak hp hπ hx]
  simpa only [true_and, true_implies, bound_weak] using
    (ratio_test (mode := false) (fun t i => p t i / π t i) x
      (fun t i => div_pos (hp t i) (hπ t i)) (fun _ _ => True))


/-- Section 6.1, strict ordinary additivity for observed choices. -/
theorem graph_additive [Fintype V] [Fintype S] {p π x : V → S → ℝ}
    (hp : ∀ t i, 0 < p t i) (hπ : ∀ t i, 0 < π t i) (hx : ∀ t i, 0 ≤ x t i) :
    Cycles true (largest (fun t u i => x u i < x t i)
      (fun t u i => (p t i / π t i) / (p u i / π u i))) ↔
    ∃ f : S → ℝ → ℝ, (∀ i, Bernoulli (f i)) ∧ ∀ t, Optimal (p t) (π t) (x t) f := by
  rw [← lemma1_additive hp hπ hx, compress]
  have h (u i) := div_pos (hp u i) (hπ u i)
  simp only [bound_strict, ← mul_div_assoc, div_lt_iff₀ (h _ _)]
  exact exists_congr fun _ => and_congr_right fun _ => forall_congr' fun _ => forall_swap

/-- Section 6.1, weak ordinary additivity for observed choices. -/
theorem graph_additive_weak [Fintype V] [Fintype S] {p π x : V → S → ℝ}
    (hp : ∀ t i, 0 < p t i) (hπ : ∀ t i, 0 < π t i) (hx : ∀ t i, 0 ≤ x t i) :
    Cycles false (largest (fun t u i => x u i < x t i)
      (fun t u i => (p t i / π t i) / (p u i / π u i))) ↔
    ∃ f : S → ℝ → ℝ, (∀ i, IncreasingConcave (f i)) ∧ ∀ t, Optimal (p t) (π t) (x t) f := by
  rw [← lemma1_additive_weak hp hπ hx, compress]
  have h (u i) := div_pos (hp u i) (hπ u i)
  simp only [bound_weak, ← mul_div_assoc, div_le_iff₀ (h _ _)]
  exact exists_congr fun _ => and_congr_right fun _ => forall_congr' fun _ => forall_swap

end
end Equilibrium.WeightGraph
