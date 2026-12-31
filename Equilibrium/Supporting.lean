import Equilibrium.CommonBeliefs
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Utility construction for the marginal test

A finite proof of the interpolation step in Appendix G. Peel off the smallest
slope as a linear term and truncate the residual function at the largest
consumption. A small negative reciprocal perturbation yields strict concavity.
Repeated quantities may have distinct slopes, including at the origin.
-/

namespace Equilibrium.CommonBeliefs
noncomputable section

open Finset
open Set (Ici)

variable {A T S H : Type*}

/-- The regularity assumptions on the Bernoulli index in Sections 6.7–6.11. -/
def Bernoulli (u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Ici 0) ∧ StrictMonoOn u (Ici 0) ∧ StrictConcaveOn ℝ (Ici 0) u

private theorem truncate_concave {f : ℝ → ℝ} (hf : Monotone f)
    (hc : ConcaveOn ℝ Set.univ f) (z m : ℝ) :
    ConcaveOn ℝ Set.univ (fun x => f (min x z) + m * x) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hh := hc.2 (Set.mem_univ (min x z)) (Set.mem_univ (min y z)) ha hb hab
  simp only [smul_eq_mul] at hh ⊢
  have hi : a * min x z + b * min y z ≤ min (a*x + b*y) z := by
    refine le_min (add_le_add (mul_le_mul_of_nonneg_left (min_le_left x z) ha)
      (mul_le_mul_of_nonneg_left (min_le_left y z) hb)) ?_
    calc
      _ ≤ a*z + b*z := add_le_add (mul_le_mul_of_nonneg_left (min_le_right x z) ha)
        (mul_le_mul_of_nonneg_left (min_le_right y z) hb)
      _ = z := by rw [← add_mul, hab, one_mul]
  linarith [hf hi]

/-- Piecewise linear interpolation with weakly falling nonnegative slopes.
A slope at a tied quantity may be anywhere within the supporting interval. -/
private theorem interpolate_aux (q : A → ℝ) (s : Finset A) :
    ∀ p : A → ℝ, (∀ i ∈ s, 0 ≤ p i) →
    (∀ i ∈ s, ∀ j ∈ s, q i < q j → p j ≤ p i) →
    ∃ f : ℝ → ℝ, Continuous f ∧ Monotone f ∧ ConcaveOn ℝ Set.univ f ∧
      ∀ i ∈ s, ∀ y, f y ≤ f (q i) + p i * (y - q i) := by
  classical
  refine Finset.strongInductionOn s ?_
  intro r ih p hp hq
  by_cases hn : r.Nonempty
  · obtain ⟨j,hj,hmax⟩ := exists_max_image r q hn
    obtain ⟨i,hi,hmin⟩ := exists_min_image (r.filter (fun k => q k = q j)) p
      ⟨j, mem_filter.mpr ⟨hj, rfl⟩⟩
    obtain ⟨hir,heq⟩ := mem_filter.mp hi
    have least (k) (hk : k ∈ r) : p i ≤ p k := by
      rcases (hmax k hk).eq_or_lt with h | h
      · exact hmin k (mem_filter.mpr ⟨hk, h⟩)
      · exact hq k hk i hir (h.trans_eq heq.symm)
    obtain ⟨f,hcf,hmf,hcc,hs⟩ := ih (r.erase i) (erase_ssubset hir) (fun k => p k - p i)
      (fun k hk => sub_nonneg.mpr (least k (mem_erase.mp hk).2))
      (fun k hk l hl h =>
        sub_le_sub_right (hq k (mem_erase.mp hk).2 l (mem_erase.mp hl).2 h) _)
    refine ⟨fun x => f (min x (q i)) + p i * x,
      (hcf.comp (continuous_id.min continuous_const)).add (continuous_const.mul continuous_id),
      fun x y h => add_le_add (hmf (min_le_min_right _ h)) (mul_le_mul_of_nonneg_left h (hp i hir)),
      truncate_concave hmf hcc _ _, ?_⟩
    intro k hk y
    have hkq : q k ≤ q i := (hmax k hk).trans_eq heq.symm
    dsimp only
    rw [min_eq_left hkq]
    by_cases hki : k = i
    · subst k
      linarith [hmf (min_le_right y (q i))]
    · have h1 := hs k (mem_erase.mpr ⟨hki, hk⟩) (min y (q i))
      have h2 := mul_le_mul_of_nonneg_left (min_le_left y (q i))
        (sub_nonneg.mpr (least k hk))
      linarith
  · exact ⟨fun _ => 0, continuous_const, monotone_const, concaveOn_const 0 convex_univ,
      fun i hi => (hn ⟨i,hi⟩).elim⟩

private theorem small [Fintype A] {q p : A → ℝ} (hp : ∀ i, 0 < p i)
    (hq : ∀ i j, q i < q j → p j < p i) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ i, δ ≤ p i) ∧ ∀ i j, q i < q j → δ ≤ p i - p j := by
  classical
  let pairs := (univ : Finset (A × A)).filter (fun ij => q ij.1 < q ij.2)
  let gaps := pairs.image (fun ij => p ij.1 - p ij.2)
  let s := insert 1 (univ.image p ∪ gaps)
  have hn : s.Nonempty := ⟨1, mem_insert_self _ _⟩
  refine ⟨s.min' hn, ?_, ?_, ?_⟩
  · have hs : s.min' hn ∈ s := min'_mem s hn
    suffices ∀ x ∈ s, 0 < x from this _ hs
    intro x hx
    rcases mem_insert.mp hx with h|h
    · exact zero_lt_one.trans_eq h.symm
    rcases mem_union.mp h with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact hp i
    · obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp h
      exact sub_pos.mpr (hq i j (mem_filter.mp hij).2)
  · intro i
    exact min'_le s _ (mem_insert_of_mem (mem_union_left _
      (mem_image.mpr ⟨i, mem_univ i, rfl⟩)))
  · intro i j h
    exact min'_le s _ (mem_insert_of_mem (mem_union_right _
      (mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)))

private def tilt (δ x : ℝ) : ℝ := -(δ / (1 + x))
private def rate (δ x : ℝ) : ℝ := δ / (1 + x)^2

private theorem below {δ x y : ℝ} (hd : 0 < δ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hne : y ≠ x) :
    tilt δ y < tilt δ x + rate δ x * (y - x) := by
  unfold tilt rate
  have hp : 0 < 1 + x := by linarith
  have hq : 0 < 1 + y := by linarith
  have eq : -(δ / (1 + x)) + δ / (1 + x)^2 * (y - x) - -(δ / (1 + y)) =
      δ * (y-x)^2 / ((1+y)*(1+x)^2) := by
    field_simp
    ring
  apply sub_pos.mp
  rw [eq]
  exact div_pos (mul_pos hd (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
    (mul_pos hq (pow_pos hp _))

private theorem tilt_strict {δ : ℝ} (hd : 0 < δ) :
    Bernoulli (tilt δ) := by
  refine ⟨?_, ?_, convex_Ici _, ?_⟩
  · have hd1 : ContinuousOn (fun x : ℝ => 1+x) (Ici 0) :=
      continuousOn_const.add continuousOn_id
    have hh : ContinuousOn (fun _ : ℝ => δ) (Ici 0) := continuousOn_const
    exact (hh.div hd1 (fun _ hx => (add_pos_of_pos_of_nonneg zero_lt_one hx).ne')).neg
  · intro x hx y _ hxy
    exact neg_lt_neg (div_lt_div_of_pos_left hd
      (add_pos_of_pos_of_nonneg zero_lt_one hx) (add_lt_add_left hxy _))
  intro x hx y hy hxy a b ha hb hab
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  simp only [smul_eq_mul]
  let z := a*x + b*y
  have hz : 0 ≤ z := add_nonneg (mul_nonneg ha.le hx) (mul_nonneg hb.le hy)
  have h1 : x ≠ z := by
    intro h
    apply hxy
    apply mul_left_cancel₀ hb.ne'
    unfold z at h
    linarith [congrArg (fun t : ℝ => t*x) hab]
  have h2 : y ≠ z := by
    intro h
    apply hxy
    apply mul_left_cancel₀ ha.ne'
    unfold z at h
    linarith [congrArg (fun t : ℝ => t*y) hab]
  have h := add_lt_add (mul_lt_mul_of_pos_left (below hd hz hx h1) ha)
    (mul_lt_mul_of_pos_left (below hd hz hy h2) hb)
  refine h.trans_eq ?_
  change _ = tilt δ z
  have hz2 : a*x+b*y = z := rfl
  linear_combination (tilt δ z - rate δ z * z) * hab + rate δ z * hz2


/-- The strict interpolation step of Lemma 1. This covers zero quantities,
ties with distinct supporting slopes, and even an empty sample. -/
theorem interpolate [Fintype A] {q p : A → ℝ} (hn : ∀ i, 0 ≤ q i)
    (hp : ∀ i, 0 < p i) (hq : ∀ i j, q i < q j → p j < p i) :
    ∃ u : ℝ → ℝ, Bernoulli u ∧
      ∀ i, ∀ y : ℝ, 0 ≤ y → u y ≤ u (q i) + p i * (y - q i) := by
  obtain ⟨δ, hd, lo, gap⟩ := small hp hq
  have hr (i) : 0 ≤ rate δ (q i) ∧ rate δ (q i) ≤ δ := by
    have h : 1 ≤ (1+q i)^2 := by nlinarith [hn i]
    have h' : (0:ℝ) < (1+q i)^2 := lt_of_lt_of_le zero_lt_one h
    exact ⟨(div_pos hd h').le, (div_le_iff₀ h').mpr (by
      simpa using mul_le_mul_of_nonneg_left h hd.le)⟩
  let r (i : A) := p i - rate δ (q i)
  have hr0 (i) : 0 ≤ r i := sub_nonneg.mpr ((hr i).2.trans (lo i))
  have hr1 (i j) (h : q i < q j) : r j ≤ r i := by
    unfold r
    linarith [(hr i).2, (hr j).1, gap i j h]
  obtain ⟨v,hc,hm,hcc,hs⟩ := interpolate_aux q univ r (fun i _ => hr0 i)
    (fun i _ j _ => hr1 i j)
  obtain ⟨ht1,ht2,ht3⟩ := tilt_strict hd
  refine ⟨tilt δ + v, ⟨ht1.add hc.continuousOn,
    fun x hx y hy h => add_lt_add_of_lt_of_le (ht2 hx hy h) (hm h.le),
    ht3.add_concaveOn (hcc.subset (Set.subset_univ _) (convex_Ici _))⟩, ?_⟩
  intro i y hy
  by_cases h : y = q i
  · simp [h]
  · have hh := hs i (mem_univ i) y
    unfold r at hh
    simp only [Pi.add_apply]
    linarith [below hd (hn i) hy h]

/-- Utility maximization when income equals the cost of the observed choice.
Weights may depend on the date and need only be positive. -/
def Optimal [Fintype S] (p π x : S → ℝ) (u : S → ℝ → ℝ) : Prop :=
  ∀ y : S → ℝ, (∀ i, 0 ≤ y i) → (∑ i, p i * y i) ≤ ∑ i, p i * x i →
    (∑ i, π i * u i (y i)) ≤ ∑ i, π i * u i (x i)

/-- Adding inequalities (14) with the observed positive weights gives
optimality at a budget equal to the observed expenditure. -/
theorem support_optimal [Fintype S] {p π x : S → ℝ} {u : S → ℝ → ℝ}
    (hπ : ∀ i, 0 < π i) {μ : ℝ} (hμ : 0 < μ)
    (hs : ∀ i, ∀ y : ℝ, 0 ≤ y → u i y ≤ u i (x i) + μ * (p i / π i) * (y - x i)) :
    Optimal p π x u := by
  intro y hy hb
  calc
    _ ≤ ∑ i, (π i * u i (x i) + μ * (p i * y i - p i * x i)) := by
      refine sum_le_sum (fun i _ => ?_)
      refine (mul_le_mul_of_nonneg_left (hs i (y i) (hy i)) (hπ i).le).trans_eq ?_
      have hn := (hπ i).ne'
      field_simp
      ring
    _ = (∑ i, π i * u i (x i)) + μ * ((∑ i, p i * y i) - ∑ i, p i * x i) := by
      rw [sum_add_distrib, ← mul_sum, sum_sub_distrib]
    _ ≤ _ := add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hμ.le (sub_nonpos.mpr hb))


/-- Lemma 1, strict EU sufficiency. Date-varying probabilities are allowed. -/
theorem eu_suff [Fintype T] [Fintype S] {p π x : T → S → ℝ}
    (hp : ∀ t i, 0 < p t i) (hπ : ∀ t i, 0 < π t i)
    (hx : ∀ t i, 0 ≤ x t i)
    (hs : Supported (fun t i => p t i / π t i) x) :
    ∃ u : ℝ → ℝ, Bernoulli u ∧ ∀ t, Optimal (p t) (π t) (x t) (fun _ => u) := by
  obtain ⟨μ, hm, he⟩ := hs
  obtain ⟨u,hu,hs⟩ := interpolate (q := fun a : T × S => x a.1 a.2)
    (p := fun a => μ a.1 * (p a.1 a.2 / π a.1 a.2)) (fun a => hx _ _)
    (fun a => mul_pos (hm _) (div_pos (hp _ _) (hπ _ _)))
    (fun a b => he b.1 b.2 a.1 a.2)
  exact ⟨u,hu, fun t => support_optimal (hπ t) (hm t) (fun i => hs (t,i))⟩

/-- Lemma 1, strict ordinary additivity sufficiency. Set all weights to one for
the ordinary model. Each good has a separate index and is compared only
against itself across dates. -/
theorem additive_suff [Fintype T] [Fintype S] {p π x : T → S → ℝ}
    (hp : ∀ t i, 0 < p t i) (hπ : ∀ t i, 0 < π t i)
    (hx : ∀ t i, 0 ≤ x t i) {μ : T → ℝ} (hm : ∀ t, 0 < μ t)
    (he : ∀ t i r, x r i < x t i → μ t * (p t i / π t i) < μ r * (p r i / π r i)) :
    ∃ u : S → ℝ → ℝ, (∀ i, Bernoulli (u i)) ∧ ∀ t, Optimal (p t) (π t) (x t) u := by
  have hc (i : S) := interpolate (q := fun t => x t i)
    (p := fun t => μ t * (p t i / π t i)) (fun t => hx t i)
    (fun t => mul_pos (hm t) (div_pos (hp t i) (hπ t i)))
    (fun r t => he t i r)
  exact ⟨fun i => (hc i).choose, fun i => (hc i).choose_spec.1,
    fun t => support_optimal (hπ t) (hm t) (fun i => (hc i).choose_spec.2 t)⟩

/-- Economic rationalizability given aggregate supplies and unobserved
incomes. The same index must work at all dates and in all states. -/
def Rational (H : Type*) [Fintype H] [Fintype S] (p : T → S → ℝ) (π : S → ℝ)
    (w : T → S → ℝ) : Prop :=
  ∃ x : H → T → S → ℝ, (∀ h t i, 0 ≤ x h t i) ∧ (∀ t i, ∑ h, x h t i = w t i) ∧
    ∀ h, ∃ u : ℝ → ℝ, Bernoulli u ∧ ∀ t, Optimal (p t) π (x h t) (fun _ => u)

theorem supports_suffice [Fintype H] [Fintype T] [Fintype S] {p w : T → S → ℝ} {π : S → ℝ}
    (hp : ∀ t i, 0 < p t i) (hπ : ∀ i, 0 < π i)
    (hf : Feasible H (adjusted p π) w) : Rational H p π w := by
  obtain ⟨x,hx,hc,hs⟩ := hf
  exact ⟨x,hx,hc, fun a => eu_suff hp (fun _ i => hπ i) (hx a) (hs a)⟩


/-! ## Dual multipliers without differentiability

A direct one-budget separation argument. Convexly mix an expensive
alternative and a cheap one to exhaust the observed budget. This puts all
right secant slopes below all left secant slopes in expenditure units.
Their separating supremum gives the multiplier even at a kink. -/

private def cost [Fintype S] (p y : S → ℝ) := ∑ i, p i * y i
private def util [Fintype S] (π : S → ℝ) (u : S → ℝ → ℝ) (y : S → ℝ) :=
  ∑ i, π i * u i (y i)

private theorem mix_bound [Fintype S] {p π x y z : S → ℝ} {u : S → ℝ → ℝ}
    (hπ : ∀ i, 0 < π i) (hu : ∀ i, ConcaveOn ℝ (Ici 0) (u i))
    (hop : Optimal p π x u)
    (hy : ∀ i, 0 ≤ y i) (hz : ∀ i, 0 ≤ z i)
    (hcy : cost p y < cost p x) (hcz : cost p x < cost p z) :
    (util π u z - util π u x) / (cost p z - cost p x) ≤
      (util π u x - util π u y) / (cost p x - cost p y) := by
  let a := (cost p z - cost p x) / (cost p z - cost p y)
  let b := (cost p x - cost p y) / (cost p z - cost p y)
  have hc : 0 < cost p z - cost p y := sub_pos.mpr (hcy.trans hcz)
  have ha : 0 < a := div_pos (sub_pos.mpr hcz) hc
  have hb : 0 < b := div_pos (sub_pos.mpr hcy) hc
  have hab : a+b = 1 := by
    unfold a b
    rw [← add_div, sub_add_sub_cancel, div_self hc.ne']
  let r (i : S) := a * y i + b * z i
  have hr (i) : 0 ≤ r i := add_nonneg (mul_nonneg ha.le (hy i)) (mul_nonneg hb.le (hz i))
  have hrCost : cost p r = cost p x := by
    calc
      cost p r = a * cost p y + b * cost p z := by
        unfold cost r
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      _ = cost p x := by
        unfold a b
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hc.ne']
        ring
  have hrutil : a * util π u y + b * util π u z ≤ util π u x := by
    refine le_trans ?_ (hop r hr hrCost.le)
    unfold util
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum (fun i _ => ?_)
    have h := (hu i).2 (hy i) (hz i) ha.le hb.le hab
    simp only [smul_eq_mul] at h
    unfold r
    linarith [mul_le_mul_of_nonneg_left h (hπ i).le]
  unfold a b at hrutil
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hc] at hrutil
  rw [div_le_div_iff₀ (sub_pos.mpr hcz) (sub_pos.mpr hcy)]
  linarith

private theorem varying [Fintype S] [DecidableEq S] (v : S → ℝ → ℝ)
    (x : S → ℝ) (j : S) (y : ℝ) :
    (∑ i, v i (if i = j then y else x i)) - ∑ i, v i (x i) = v j y - v j (x j) := by
  rw [← sum_sub_distrib]
  calc
    _ = ∑ i, if i = j then v i y - v i (x i) else 0 := by
      exact sum_congr rfl fun i _ => by by_cases h : i = j <;> simp [h]
    _ = _ := by simp

/-- At every date with positive expenditure a positive multiplier supports
all the components at once. The proof uses no derivatives or interiority. -/
theorem one_budget [Fintype S] {p π x : S → ℝ} {u : S → ℝ → ℝ}
    (hp : ∀ i, 0 < p i) (hπ : ∀ i, 0 < π i) (hx : ∀ i, 0 ≤ x i)
    (ha : ∃ i, 0 < x i)
    (hu : ∀ i, ConcaveOn ℝ (Ici 0) (u i)) (hm : ∀ i, StrictMonoOn (u i) (Ici 0))
    (hop : Optimal p π x u) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ i, ∀ y : ℝ, 0 ≤ y →
      u i y ≤ u i (x i) + μ * (p i / π i) * (y - x i) := by
  classical
  obtain ⟨i0,hx0⟩ := ha
  have hcx : 0 < cost p x := by
    exact lt_of_lt_of_le (mul_pos (hp i0) hx0)
      (single_le_sum (f := fun i => p i * x i)
        (fun i _ => mul_nonneg (hp i).le (hx i)) (mem_univ i0))
  let R : Set ℝ := {r | ∃ z : S → ℝ, (∀ i, 0 ≤ z i) ∧ cost p x < cost p z ∧
    r = (util π u z - util π u x) / (cost p z - cost p x)}
  have upper (y : S → ℝ) (hy : ∀ i, 0 ≤ y i) (hcy : cost p y < cost p x) :
      ∀ r ∈ R, r ≤ (util π u x - util π u y) / (cost p x - cost p y) := by
    rintro r ⟨z,hz,hcz,rfl⟩
    exact mix_bound hπ hu hop hy hz hcy hcz
  have bounded : BddAbove R :=
    ⟨_, upper (fun _ => 0) (fun _ => le_rfl) (by simpa [cost] using hcx)⟩
  let better (i : S) := x i + 1
  have better_pos (i) : x i < better i := lt_add_one _
  have better_nn (i) := (hx i).trans (better_pos i).le
  have expensive : cost p x < cost p better :=
    sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (better_pos i).le (hp i).le)
      ⟨i0, mem_univ i0, mul_lt_mul_of_pos_left (better_pos i0) (hp i0)⟩
  have better_u : util π u x < util π u better := by
    have hu' (i) := mul_lt_mul_of_pos_left (hm i (hx i) (better_nn i) (better_pos i)) (hπ i)
    exact sum_lt_sum (fun i _ => (hu' i).le) ⟨i0,mem_univ i0,hu' i0⟩
  have member : (util π u better - util π u x) / (cost p better - cost p x) ∈ R :=
    ⟨better, better_nn, expensive, rfl⟩
  let μ := sSup R
  have hμ : 0 < μ := lt_of_lt_of_le
    (div_pos (sub_pos.mpr better_u) (sub_pos.mpr expensive)) (le_csSup bounded member)
  have dual (y : S → ℝ) (hy : ∀ i, 0 ≤ y i) :
      util π u y - util π u x ≤ μ * (cost p y - cost p x) := by
    rcases lt_trichotomy (cost p y) (cost p x) with h | h | h
    · have h1 : μ ≤ (util π u x - util π u y) / (cost p x - cost p y) :=
        csSup_le ⟨_,member⟩ (upper y hy h)
      linarith [(le_div_iff₀ (sub_pos.mpr h)).mp h1]
    · rw [h, sub_self, mul_zero]
      exact sub_nonpos.mpr (hop y hy h.le)
    · apply (div_le_iff₀ (sub_pos.mpr h)).mp
      exact le_csSup bounded ⟨y,hy,h,rfl⟩
  refine ⟨μ, hμ, fun i y hy => ?_⟩
  have h := dual (fun j => if j = i then y else x j)
    (fun j => by dsimp only; split <;> first | exact hy | exact hx j)
  unfold util cost at h
  rw [varying (fun j z => π j * u j z) x i y, varying (fun j z => p j * z) x i y] at h
  apply le_of_mul_le_mul_left _ (hπ i)
  have hi := (hπ i).ne'
  rw [mul_add, ← mul_assoc, ← mul_assoc, mul_comm (π i) μ, mul_assoc μ (π i) (p i / π i),
    mul_div_cancel₀ _ hi]
  linarith


private def SupportsAt (u : ℝ → ℝ) (x m : ℝ) : Prop :=
  ∀ y, 0 ≤ y → u y ≤ u x + m * (y - x)

private theorem strict_order {u : ℝ → ℝ} (hu : StrictConcaveOn ℝ (Ici 0) u)
    {x y m n : ℝ} (hy : 0 ≤ y) (h : y < x)
    (hx : SupportsAt u x m) (gy : SupportsAt u y n) : m < n := by
  by_contra! hnm
  have hn := hy.trans h.le
  have hh := hu.2 hn hy h.ne' (show (0:ℝ) < 1/2 by norm_num)
    (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hh
  have hm : 0 ≤ 1/2*x + 1/2*y := by linarith
  linarith [hx _ hm, gy _ hm, mul_nonneg (sub_nonneg.mpr hnm) (sub_nonneg.mpr h.le)]

/-- Necessary comparisons, using only comparisons between states/goods with
the same utility component. Zero-income dates are handled separately. -/
private theorem multipliers [Fintype T] [Fintype S] {p π x : T → S → ℝ}
    (hp : ∀ t i, 0 < p t i) (hπ : ∀ t i, 0 < π t i) (hx : ∀ t i, 0 ≤ x t i)
    {u : S → ℝ → ℝ} (hu : ∀ i, ConcaveOn ℝ (Ici 0) (u i))
    (hm : ∀ i, StrictMonoOn (u i) (Ici 0))
    (hop : ∀ t, Optimal (p t) (π t) (x t) u)
    (cmp : ℝ → ℝ → Prop) (hcmp : ∀ a b, a < b → cmp a b)
    (hord : ∀ i : S, ∀ y z m n : ℝ, 0 ≤ z → z < y →
      SupportsAt (u i) y m → SupportsAt (u i) z n → cmp m n) :
    ∃ μ : T → ℝ, (∀ t, 0 < μ t) ∧
      ∀ t i r j, u i = u j → x r j < x t i →
        cmp (μ t * (p t i / π t i)) (μ r * (p r j / π r j)) := by
  classical
  let active (t : T) := ∃ i, 0 < x t i
  let ρ t i := p t i / π t i
  have hp' (t i) : 0 < ρ t i := div_pos (hp t i) (hπ t i)
  have pick (t : T) : ∃ μ : ℝ, 0 < μ ∧
      (active t → ∀ i, SupportsAt (u i) (x t i) (μ * ρ t i)) := by
    by_cases h : active t
    · obtain ⟨μ,h1,h2⟩ := one_budget (hp t) (hπ t) (hx t) h hu hm (hop t)
      exact ⟨μ,h1,fun _ => h2⟩
    · exact ⟨1,zero_lt_one,fun h' => (h h').elim⟩
  let ν (t : T) := (pick t).choose
  let ratio (a : T × S × T × S) := ν a.1 * ρ a.1 a.2.1 / ρ a.2.2.1 a.2.2.2
  let r := insert 0 (univ.image ratio)
  have hn : r.Nonempty := ⟨0,mem_insert_self _ _⟩
  let B := r.max' hn + 1
  have high (a : T × S × T × S) : ratio a < B :=
    lt_of_le_of_lt (le_max' r _ (mem_insert_of_mem (mem_image.mpr
      ⟨a,mem_univ _,rfl⟩))) (lt_add_one _)
  have hb : 0 < B := lt_of_le_of_lt (le_max' r 0 (mem_insert_self _ _)) (lt_add_one _)
  refine ⟨fun t => if active t then ν t else B, fun t => ?_, ?_⟩
  · dsimp only
    split
    · exact (pick t).choose_spec.1
    · exact hb
  intro t i s j hij h
  have ht : active t := ⟨i,lt_of_le_of_lt (hx s j) h⟩
  dsimp only
  rw [if_pos ht]
  by_cases hs : active s
  · rw [if_pos hs]
    refine hord i _ _ _ _ (hx s j) h ((pick t).choose_spec.2 ht i) ?_
    rw [hij]
    exact (pick s).choose_spec.2 hs j
  · rw [if_neg hs]
    exact hcmp _ _ ((div_lt_iff₀ (hp' s j)).mp (high (t,i,s,j)))

/-- Lemma 1, strict EU equivalence, including zero income and repeated choices. -/
theorem lemma1_eu [Fintype T] [Fintype S] {p π x : T → S → ℝ}
    (hp : ∀ t i, 0 < p t i) (hπ : ∀ t i, 0 < π t i) (hx : ∀ t i, 0 ≤ x t i) :
    Supported (fun t i => p t i / π t i) x ↔
      ∃ u : ℝ → ℝ, Bernoulli u ∧ ∀ t, Optimal (p t) (π t) (x t) (fun _ => u) := by
  refine ⟨eu_suff hp hπ hx, ?_⟩
  rintro ⟨u,hu,ho⟩
  obtain ⟨μ,hμ,h⟩ := multipliers hp hπ hx (u := fun _ => u)
    (fun _ => hu.2.2.concaveOn) (fun _ => hu.2.1) ho (· < ·) (fun _ _ h => h)
    (fun _ _ _ _ _ => strict_order hu.2.2)
  exact ⟨μ,hμ,fun t i s j => h t i s j rfl⟩

/-- Lemma 1, strict ordinary additivity equivalence, with optional weights. -/
theorem lemma1_additive [Fintype T] [Fintype S] {p π x : T → S → ℝ}
    (hp : ∀ t i, 0 < p t i) (hπ : ∀ t i, 0 < π t i) (hx : ∀ t i, 0 ≤ x t i) :
    (∃ μ : T → ℝ, (∀ t, 0 < μ t) ∧ ∀ t i r,
      x r i < x t i → μ t * (p t i / π t i) < μ r * (p r i / π r i)) ↔
    ∃ u : S → ℝ → ℝ, (∀ i, Bernoulli (u i)) ∧ ∀ t, Optimal (p t) (π t) (x t) u := by
  constructor
  · rintro ⟨μ, hm, he⟩
    exact additive_suff hp hπ hx hm he
  rintro ⟨u,hu,ho⟩
  obtain ⟨μ,hμ,h⟩ := multipliers hp hπ hx
    (fun i => (hu i).2.2.concaveOn) (fun i => (hu i).2.1) ho (· < ·) (fun _ _ h => h)
    (fun i _ _ _ _ => strict_order (hu i).2.2)
  exact ⟨μ,hμ,fun t i s => h t i s i rfl⟩

/-- The equilibrium version of strict EU, with unobserved incomes. -/
theorem rational_iff [Fintype H] [Fintype T] [Fintype S] {p w : T → S → ℝ}
    {π : S → ℝ} (hp : ∀ t i, 0 < p t i) (hπ : ∀ i, 0 < π i) :
    Rational H p π w ↔ Feasible H (adjusted p π) w := by
  refine ⟨?_, supports_suffice hp hπ⟩
  rintro ⟨x,hx,hc,hu⟩
  exact ⟨x,hx,hc, fun a => (lemma1_eu hp (fun _ i => hπ i) (hx a)).mpr (hu a)⟩

/-- Theorem 7 with actual utility maximization, for every finite dataset. -/
theorem theorem7_eu [Fintype H] [Fintype T] {p w : T → Bool → ℝ} {π : Bool → ℝ}
    (hH : 2 ≤ Fintype.card H)
    (hp : ∀ t i, 0 < p t i) (hπ : ∀ i, 0 < π i) (hw : ∀ t i, 0 ≤ w t i) :
    Rational H p π w ↔ Ordered (adjusted p π) w :=
  (rational_iff hp hπ).trans (theorem7 hH (fun t i => div_pos (hp t i) (hπ i)) hw)

/-- Theorem 8, sufficiency with actual utility maximization. -/
theorem theorem8_suff_eu [Fintype H] [Fintype T] [Fintype S] {p w : T → S → ℝ}
    {π : S → ℝ} (hH : Fintype.card T ≤ Fintype.card H)
    (hp : ∀ t i, 0 < p t i) (hπ : ∀ i, 0 < π i) (hw : ∀ t i, 0 ≤ w t i) :
    Rational H p π w ↔ Ordered (adjusted p π) w :=
  (rational_iff hp hπ).trans (theorem8_suff hH (fun t i => div_pos (hp t i) (hπ i)) hw)

/-- Theorem 8, sharpness with actual utility maximization. -/
theorem theorem8_sharp_eu [Fintype H] [Fintype S] {n : ℕ}
    (hne : 0 < Fintype.card H) (hlt : Fintype.card H < n)
    {e m c : S} (hem : e ≠ m) (hec : e ≠ c) (hmc : m ≠ c)
    {π : S → ℝ} (hπ : ∀ i, 0 < π i) :
    ∃ (p : S → ℝ) (w : Fin n → S → ℝ),
      (∀ i, 0 < p i) ∧ (∀ t i, 0 < w t i) ∧
      Ordered (adjusted (fun _ => p) π) w ∧
      ¬ Rational H (fun _ => p) π w := by
  obtain ⟨p,w,hp,hw,ho,hn⟩ := theorem8_sharp hne hlt hem hec hmc hπ
  exact ⟨p,w,hp,hw,ho, fun h => hn ((rational_iff (fun _ => hp) hπ).mp h)⟩

/-- Proposition 4 with actual utility maximization for every common belief. -/
theorem proposition4_eu [Fintype H] [Fintype S] {n : ℕ}
    (hne : 0 < Fintype.card H) (hlt : Fintype.card H < n)
    {a b c : S} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ (p w : Fin n → S → ℝ), (∀ t i, 0 < p t i) ∧ (∀ t i, 0 < w t i) ∧
      (∀ z : ℝ, 0 < z → Ordered (adjusted p (fun _ => z)) w) ∧
      ∀ π : S → ℝ, (∀ i, 0 < π i) → ¬ Rational H p π w := by
  obtain ⟨p,w,hp,hw,ho,hn⟩ := proposition4 hne hlt hab hac hbc
  exact ⟨p,w,hp,hw,ho,fun π hπ h => hn π hπ ((rational_iff hp hπ).mp h)⟩


/-! ## The weakly concave variants of Lemma 1 -/

def IncreasingConcave (u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Ici 0) ∧ StrictMonoOn u (Ici 0) ∧ ConcaveOn ℝ (Ici 0) u

/-- Weak interpolation. Remove a common positive linear term before the
finite recursion, so strict monotonicity holds even beyond the sample. -/
theorem interpolate_weak [Fintype A] {q p : A → ℝ} (hp : ∀ i, 0 < p i)
    (hq : ∀ i j, q i < q j → p j ≤ p i) :
    ∃ u : ℝ → ℝ, IncreasingConcave u ∧
      ∀ i, ∀ y : ℝ, 0 ≤ y → u y ≤ u (q i) + p i * (y - q i) := by
  classical
  let s := insert 1 (univ.image p)
  have hn : s.Nonempty := ⟨1,mem_insert_self _ _⟩
  let δ := s.min' hn
  have hd : 0 < δ := by
    have hm : δ ∈ s := min'_mem s hn
    rcases mem_insert.mp hm with h|h
    · exact zero_lt_one.trans_eq h.symm
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    exact (hp i).trans_eq hi
  have hδ (i) : δ ≤ p i := min'_le s _ (mem_insert_of_mem
    (mem_image.mpr ⟨i, mem_univ i, rfl⟩))
  obtain ⟨v,hc,hm,hcc,hs⟩ := interpolate_aux q univ (fun i => p i - δ)
    (fun i _ => sub_nonneg.mpr (hδ i))
    (fun i _ j _ h => sub_le_sub_right (hq i j h) _)
  refine ⟨fun x => v x + δ*x,
    ⟨(hc.add (continuous_const.mul continuous_id)).continuousOn,
      fun _ _ _ _ h => add_lt_add_of_le_of_lt (hm h.le) (mul_lt_mul_of_pos_left h hd),
      convex_Ici _, ?_⟩, ?_⟩
  · intro x _ y _ a b ha hb hab
    have h := hcc.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [smul_eq_mul] at h ⊢
    linarith
  · intro i y _
    dsimp only
    linarith [hs i (mem_univ i) y]

private theorem weak_order {u : ℝ → ℝ} {x y m n : ℝ} (hy : 0 ≤ y) (h : y < x)
    (hx : SupportsAt u x m) (gy : SupportsAt u y n) : m ≤ n := by
  by_contra! hnm
  linarith [hx _ hy,gy _ (hy.trans h.le),mul_pos (sub_pos.mpr hnm) (sub_pos.mpr h)]

/-- Lemma 1 for weakly concave state-independent expected utility. -/
theorem lemma1_eu_weak [Fintype T] [Fintype S] {p π x : T → S → ℝ}
    (hp : ∀ t i, 0 < p t i) (hπ : ∀ t i, 0 < π t i) (hx : ∀ t i, 0 ≤ x t i) :
    (∃ μ : T → ℝ, (∀ t, 0 < μ t) ∧ ∀ t i r j,
      x r j < x t i → μ t * (p t i / π t i) ≤ μ r * (p r j / π r j)) ↔
      ∃ u : ℝ → ℝ, IncreasingConcave u ∧ ∀ t, Optimal (p t) (π t) (x t) (fun _ => u) := by
  constructor
  · rintro ⟨μ, hm, he⟩
    obtain ⟨u,hu,hs⟩ := interpolate_weak (q := fun a : T × S => x a.1 a.2)
      (p := fun a => μ a.1 * (p a.1 a.2 / π a.1 a.2))
      (fun a => mul_pos (hm _) (div_pos (hp _ _) (hπ _ _)))
      (fun a b => he b.1 b.2 a.1 a.2)
    exact ⟨u,hu, fun t => support_optimal (hπ t) (hm t) (fun i => hs (t,i))⟩
  rintro ⟨u,hu,ho⟩
  obtain ⟨μ,hμ,h⟩ := multipliers hp hπ hx (u := fun _ => u)
    (fun _ => hu.2.2) (fun _ => hu.2.1) ho (· ≤ ·) (fun _ _ h => h.le)
    (fun _ _ _ _ _ => weak_order)
  exact ⟨μ,hμ,fun t i s j => h t i s j rfl⟩

/-- Lemma 1 for weakly concave ordinary additive preferences. -/
theorem lemma1_additive_weak [Fintype T] [Fintype S] {p π x : T → S → ℝ}
    (hp : ∀ t i, 0 < p t i) (hπ : ∀ t i, 0 < π t i) (hx : ∀ t i, 0 ≤ x t i) :
    (∃ μ : T → ℝ, (∀ t, 0 < μ t) ∧ ∀ t i r,
      x r i < x t i → μ t * (p t i / π t i) ≤ μ r * (p r i / π r i)) ↔
    ∃ u : S → ℝ → ℝ, (∀ i, IncreasingConcave (u i)) ∧ ∀ t, Optimal (p t) (π t) (x t) u := by
  constructor
  · rintro ⟨μ, hm, he⟩
    have hc (i : S) := interpolate_weak (q := fun t => x t i)
      (p := fun t => μ t * (p t i / π t i))
      (fun t => mul_pos (hm t) (div_pos (hp t i) (hπ t i)))
      (fun r t => he t i r)
    exact ⟨fun i => (hc i).choose, fun i => (hc i).choose_spec.1,
      fun t => support_optimal (hπ t) (hm t) (fun i => (hc i).choose_spec.2 t)⟩
  rintro ⟨u,hu,ho⟩
  obtain ⟨μ,hμ,h⟩ := multipliers hp hπ hx (fun i => (hu i).2.2)
    (fun i => (hu i).2.1) ho (· ≤ ·) (fun _ _ h => h.le)
    (fun _ _ _ _ _ => weak_order)
  exact ⟨μ,hμ,fun t i s => h t i s i rfl⟩

end
end Equilibrium.CommonBeliefs
