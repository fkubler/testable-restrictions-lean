import Equilibrium.Base
import Mathlib.Data.Fintype.Prod

/-!
# Common beliefs and hidden incomes (Sections 6.7–6.11)

All prices ρ in the tests are adjusted prices, p / π. We work directly at the
finite supporting-slope criterion (7). No claim about interpolation to utility
functions is needed or assumed here. The budget of a consumer at a date can
be chosen equal to the cost of the constructed allocation.
-/

namespace Equilibrium.CommonBeliefs

noncomputable section

open Finset

variable {T S H : Type*}

/-- Equation (9), including the restriction at a price tie. -/
def Ordered (ρ w : T → S → ℝ) : Prop :=
  ∀ t i j, w t j < w t i → ρ t i < ρ t j

/-- Equation (7) for a single Bernoulli index, comparing *all* dates and states. -/
def Supported (ρ x : T → S → ℝ) : Prop :=
  ∃ μ : T → ℝ, (∀ t, 0 < μ t) ∧
    ∀ t i u j, x u j < x t i → μ t * ρ t i < μ u * ρ u j

/-- Nonnegative allocations, market clearing and a separate multiplier system per person. -/
def Feasible (H : Type*) [Fintype H] (ρ w : T → S → ℝ) : Prop :=
  ∃ x : H → T → S → ℝ, (∀ h t i, 0 ≤ x h t i) ∧
    (∀ t i, ∑ h, x h t i = w t i) ∧ ∀ h, Supported ρ (x h)

/-- Necessity of (9) in arbitrary finite populations. -/
theorem order_necessary [Fintype H] {ρ w : T → S → ℝ}
    (h : Feasible H ρ w) : Ordered ρ w := by
  obtain ⟨x, _, hc, hs⟩ := h
  intro t i j hw
  by_contra! hji
  apply (not_le_of_gt hw)
  rw [← hc t i, ← hc t j]
  refine sum_le_sum fun a _ => ?_
  obtain ⟨μ, hm, he⟩ := hs a
  exact le_of_not_gt fun hlt =>
    (not_lt_of_ge (mul_le_mul_of_nonneg_left hji (hm t).le)) (he t i t j hlt)

/-- A strict upper bound, also valid for an empty index set. -/
private theorem larger {A : Type*} [Fintype A] (f : A → ℝ) :
    ∃ B : ℝ, 1 < B ∧ ∀ a, f a < B := by
  by_cases h : (univ : Finset A).Nonempty
  · obtain ⟨a, _, ha⟩ := exists_max_image univ f h
    exact ⟨max 1 (f a) + 1, by linarith [le_max_left (1 : ℝ) (f a)],
      fun b => by linarith [ha b (mem_univ b), le_max_right (1 : ℝ) (f a)]⟩
  · exact ⟨2, by norm_num, fun a => (h ⟨a, mem_univ a⟩).elim⟩

/-- A common factor by which to separate consecutive price bands. -/
private theorem bands [Fintype T] [Fintype S] {ρ : T → S → ℝ}
    (hp : ∀ t i, 0 < ρ t i) :
    ∃ B : ℝ, 1 < B ∧ ∀ t i u j, ρ t i < B * ρ u j := by
  obtain ⟨B, hb, h⟩ := larger (fun a : T × S × T × S =>
    ρ a.1 a.2.1 / ρ a.2.2.1 a.2.2.2)
  exact ⟨B, hb, fun t i u j => (div_lt_iff₀ (hp u j)).mp (h (t,i,u,j))⟩

/-- Appendix L, Step 2. Rank by the number of dates with strictly larger
riskless consumption. Repeated consumptions cause no difficulty. -/
theorem riskless [Fintype T] [Fintype S] {ρ : T → S → ℝ}
    (hp : ∀ t i, 0 < ρ t i) (b : T → ℝ) : Supported ρ (fun t _ => b t) := by
  classical
  obtain ⟨B, hb, h⟩ := bands hp
  have Bpos : 0 < B := lt_trans zero_lt_one hb
  let upper := fun t => univ.filter (fun u => b t < b u)
  refine ⟨fun t => B ^ (upper t).card, fun _ => pow_pos Bpos _, ?_⟩
  intro t i u j hbt
  have sub : upper t ⊂ upper u := by
    refine ⟨fun a ha => ?_, fun bad => ?_⟩
    · exact mem_filter.mpr ⟨mem_univ a, lt_trans hbt (mem_filter.mp ha).2⟩
    · have hself : t ∈ upper t := bad (mem_filter.mpr ⟨mem_univ t, hbt⟩)
      exact (lt_irrefl (b t)) (mem_filter.mp hself).2
  have step : (upper t).card + 1 ≤ (upper u).card := card_lt_card sub
  calc
    B ^ (upper t).card * ρ t i < B ^ (upper t).card * (B * ρ u j) :=
      mul_lt_mul_of_pos_left (h t i u j) (pow_pos Bpos _)
    _ = B ^ ((upper t).card + 1) * ρ u j := by rw [pow_succ, mul_assoc]
    _ ≤ B ^ (upper u).card * ρ u j :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb.le step) (hp u j).le

/-- Appendix L, Step 3. There is at most one positive spread at any date.
Choose K uniformly large. The slope at a positive spread d is 1/(K+d),
whereas every slope at zero is at least 1/K. -/
private theorem spread_support [Fintype T] {ρ x : T → Bool → ℝ}
    (hp : ∀ t i, 0 < ρ t i) (hx : ∀ t i, 0 ≤ x t i)
    (hz : ∀ t i, 0 < x t i → x t (!i) = 0 ∧ ρ t i < ρ t (!i)) :
    Supported ρ x := by
  let d := fun t => x t false + x t true
  let p := fun t => min (ρ t false) (ρ t true)
  have pd (t) : 0 ≤ d t := add_nonneg (hx t false) (hx t true)
  have pp (t) : 0 < p t := lt_min (hp t false) (hp t true)
  have positive (t i) (h : 0 < x t i) : d t = x t i ∧ p t = ρ t i := by
    obtain ⟨h0, hlt⟩ := hz t i h
    cases i
    · exact ⟨by simp [d, show x t true = 0 from h0], min_eq_left hlt.le⟩
    · exact ⟨by simp [d, show x t false = 0 from h0], min_eq_right hlt.le⟩
  obtain ⟨K, hK, bound⟩ := larger (fun a : T × Bool =>
    (d a.1 * p a.1) / (ρ a.1 a.2 - p a.1))
  have hk : 0 < K := lt_trans zero_lt_one hK
  have hd (t) : 0 < K + d t := add_pos_of_pos_of_nonneg hk (pd t)
  have hden (t) : 0 < (K + d t) * p t := mul_pos (hd t) (pp t)
  let μ := fun t => 1 / ((K + d t) * p t)
  have pos_slope (t i) (h : 0 < x t i) : μ t * ρ t i = 1 / (K + x t i) := by
    obtain ⟨dh, ph⟩ := positive t i h
    unfold μ
    rw [← dh, ← ph, div_mul_eq_mul_div]
    exact (div_eq_div_iff (hden t).ne' (hd t).ne').mpr (by ring)
  have zero_slope (t i) (h : x t i = 0) : 1 / K ≤ μ t * ρ t i := by
    unfold μ
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hk (hden t)]
    have low : p t ≤ ρ t i := by
      cases i
      · exact min_le_left _ _
      · exact min_le_right _ _
    rcases low.eq_or_lt with he | hl
    · have h0 : x t (!i) = 0 := by
        by_contra hn
        have hpos := lt_of_le_of_ne (hx t (!i)) (Ne.symm hn)
        have hlt : ρ t (!i) < ρ t i := by simpa using (hz t (!i) hpos).2
        exact (ne_of_lt hlt) ((positive t (!i) hpos).2.symm.trans he)
      have hd0 : d t = 0 := by
        cases i <;> simp only [Bool.not_false, Bool.not_true] at h0 <;> simp [d, h, h0]
      rw [hd0, he]
      exact le_of_eq (by ring)
    · have hbnd : d t * p t < K * (ρ t i - p t) :=
        (div_lt_iff₀ (sub_pos.mpr hl)).mp (bound (t, i))
      linarith
  refine ⟨μ, fun t => one_div_pos.mpr (hden t), ?_⟩
  intro t i u j hlt
  rw [pos_slope t i (lt_of_le_of_lt (hx u j) hlt)]
  rcases (hx u j).eq_or_lt with h0 | hpos
  · refine lt_of_lt_of_le ?_ (zero_slope u j h0.symm)
    exact div_lt_div_of_pos_left zero_lt_one hk
      (lt_add_of_pos_right _ (lt_of_le_of_lt (hx u j) hlt))
  · rw [pos_slope u j hpos]
    exact div_lt_div_of_pos_left zero_lt_one (add_pos hk hpos)
      (add_lt_add_left hlt _)


/-- Theorem 7 at criterion (7). No relabelling of states is assumed.
The state with greater supply may change between observations. -/
theorem theorem7 [Fintype H] [Fintype T] {ρ w : T → Bool → ℝ}
    (hH : 2 ≤ Fintype.card H) (hp : ∀ t i, 0 < ρ t i) (hw : ∀ t i, 0 ≤ w t i) :
    Feasible H ρ w ↔ Ordered ρ w := by
  classical
  refine ⟨order_necessary, fun ho => ?_⟩
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hH
  let base t := min (w t false) (w t true)
  let d t i := w t i - base t
  have hb (t) : 0 ≤ base t := le_min (hw t false) (hw t true)
  have hd (t i) : 0 ≤ d t i := by
    apply sub_nonneg.mpr
    cases i
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hs : Supported ρ d := by
    refine spread_support hp hd (fun t i hi => ?_)
    have lt : w t (!i) < w t i := by
      have hh := sub_pos.mp hi
      cases i
      · exact (min_lt_iff.mp hh).resolve_left (lt_irrefl _)
      · exact (min_lt_iff.mp hh).resolve_right (lt_irrefl _)
    refine ⟨?_, ho t i (!i) lt⟩
    cases i
    · exact sub_eq_zero.mpr (min_eq_right lt.le).symm
    · exact sub_eq_zero.mpr (min_eq_left lt.le).symm
  let x (h : H) t i := (if h = a then base t else 0) + (if h = b then d t i else 0)
  refine ⟨x, ?_, ?_, ?_⟩
  · intro h t i
    exact add_nonneg (by split <;> first | exact hb t | exact le_rfl)
      (by split <;> first | exact hd t i | exact le_rfl)
  · intro t i
    simp [x, sum_add_distrib, d]
  · intro h
    by_cases ha : h = a
    · simpa [x, ha, hab] using riskless hp base
    by_cases hbb : h = b
    · simpa [x, hbb, Ne.symm hab] using hs
    · simpa [x, ha, hbb] using riskless hp (fun _ => 0)

/-- Theorem 8, sufficiency. A designated consumer receives all the supply at
one date. The common bound separates their active and inactive slopes. -/
theorem theorem8_suff [Fintype H] [Fintype T] [Fintype S] {ρ w : T → S → ℝ}
    (hH : Fintype.card T ≤ Fintype.card H)
    (hp : ∀ t i, 0 < ρ t i) (hw : ∀ t i, 0 ≤ w t i) :
    Feasible H ρ w ↔ Ordered ρ w := by
  classical
  refine ⟨order_necessary, fun ho => ?_⟩
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hH
  obtain ⟨B,hB,hband⟩ := bands hp
  let x (h : H) t i := if h = f t then w t i else (0 : ℝ)
  refine ⟨x, fun h t i => ?_, fun t i => ?_, fun h => ?_⟩
  · unfold x; split <;> first | exact hw t i | exact le_rfl
  · simp [x]
  · refine ⟨fun t => if h = f t then 1 else B, fun t => ?_, ?_⟩
    · dsimp only
      split
      · exact zero_lt_one
      · exact lt_trans zero_lt_one hB
    intro t i u j hlt
    by_cases ht : h = f t
    · by_cases hu : h = f u
      · have heq : t = u := f.injective (ht.symm.trans hu)
        subst u
        simp only [x, ht, if_true, one_mul] at hlt ⊢
        exact ho t i j hlt
      · simp only [ht, if_true, one_mul, if_neg hu, if_neg (show f t ≠ f u from ht ▸ hu)]
        exact hband t i u j
    · have hnn : 0 ≤ x h u j := by unfold x; split <;> first | exact hw u j | exact le_rfl
      have hbad : 0 < x h t i := lt_of_le_of_lt hnn hlt
      simp [x, ht] at hbad


/-! ## The sharp population bound and the obstruction for unknown beliefs -/

/-- The sequence of middle supplies in Appendix M. -/
private def middle (N : ℝ) : ℕ → ℝ
  | 0 => N + 1
  | t + 1 => N * (middle N t + 1) + 1

private theorem middle_gt {N : ℝ} (hN : 1 ≤ N) (t : ℕ) : N < middle N t := by
  induction t with
  | zero => rw [middle]; linarith
  | succ t ih =>
    rw [middle]
    have hn : 0 < N := by linarith
    linarith [mul_pos hn (lt_trans hn ih)]

private theorem middle_step {N : ℝ} (hN : 1 ≤ N) {t u : ℕ} (htu : t < u) :
    N * (middle N t + 1) < middle N u := by
  have hm : StrictMono (middle N) := by
    refine strictMono_nat_of_lt_succ (fun i => ?_)
    rw [middle]
    have hi := middle_gt hN i
    linarith [mul_nonneg (sub_nonneg.mpr hN) (show 0 ≤ middle N i by linarith)]
  refine lt_of_lt_of_le ?_ (hm.monotone (show t + 1 ≤ u from htu))
  rw [middle]
  linarith

private theorem share [Fintype H] (hne : 0 < Fintype.card H) (x : H → ℝ) :
    ∃ h, ∑ k, x k ≤ (Fintype.card H : ℝ) * x h := by
  obtain ⟨h,_,hmax⟩ := exists_max_image univ x
    (by simpa only [← card_pos, card_univ] using hne)
  refine ⟨h, ?_⟩
  calc
    ∑ k, x k ≤ ∑ _k : H, x h := sum_le_sum (fun k hk => hmax k hk)
    _ = _ := by simp

/-- A common impossibility argument for Theorem 8 and Proposition 4. We need
only one cheap state, one expensive state, and a middle state at each date.
Their identities need not be the same at different dates. -/
private theorem scarcity [Fintype H] {n : ℕ}
    (hne : 0 < Fintype.card H) (hlt : Fintype.card H < n)
    {ρ w : Fin n → S → ℝ} (e m : Fin n → S) (c : S)
    (he : ∀ t, w t (e t) = 1)
    (hm : ∀ t, w t (m t) = middle (Fintype.card H) t.val)
    (hc : ∀ t, w t c = middle (Fintype.card H) t.val + 1)
    (hgap : ∀ r s, r < s →
        2 * ρ r c ≤ ρ r (m r) ∧ ρ s (e s) ≤ 2 * ρ s (m s)) :
    ¬ Feasible H ρ w := by
  rintro ⟨x, hx, clear, hs⟩
  have hN : (1 : ℝ) ≤ Fintype.card H := by exact_mod_cast hne
  have hNpos : (0 : ℝ) < Fintype.card H := by linarith
  have hub (a t i) : x a t i ≤ w t i := by
    rw [← clear t i]
    exact single_le_sum (fun b _ => hx b t i) (mem_univ a)
  have pick (t : Fin n) : ∃ a : H, middle (Fintype.card H) t.val ≤
      (Fintype.card H : ℝ) * x a t (m t) := by
    rw [← hm t, ← clear t (m t)]
    exact share hne (fun a => x a t (m t))
  let f (t : Fin n) := (pick t).choose
  have stop (r s : Fin n) (hrs : r < s) (hfs : f r = f s) : False := by
    have hr : middle (Fintype.card H) r.val ≤
        (Fintype.card H : ℝ) * x (f r) r (m r) := (pick r).choose_spec
    have ht : middle (Fintype.card H) s.val ≤
        (Fintype.card H : ℝ) * x (f s) s (m s) := (pick s).choose_spec
    rw [← hfs] at ht
    have c1 : x (f r) s (e s) < x (f r) r (m r) := by
      refine lt_of_le_of_lt (hub _ _ _) ?_
      rw [he]
      apply lt_of_mul_lt_mul_left _ hNpos.le
      rw [mul_one]
      exact lt_of_lt_of_le (middle_gt hN r.val) hr
    have c2 : x (f r) r c < x (f r) s (m s) := by
      refine lt_of_le_of_lt (hub _ _ _) ?_
      rw [hc]
      exact lt_of_mul_lt_mul_left
        (lt_of_lt_of_le (middle_step hN (show r.val < s.val from hrs)) ht) hNpos.le
    obtain ⟨μ, hμ, hμx⟩ := hs (f r)
    obtain ⟨g1,g2⟩ := hgap r s hrs
    have h1 := hμx r (m r) s (e s) c1
    have h2 := hμx s (m s) r c c2
    linarith [mul_le_mul_of_nonneg_left g1 (hμ r).le,
      mul_le_mul_of_nonneg_left g2 (hμ s).le]
  obtain ⟨r,s,hrs,hfs⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa using hlt)
  rcases lt_or_gt_of_ne hrs with h | h
  · exact stop r s h hfs
  · exact stop s r h hfs.symm


/-- State prices divided by the fixed common probabilities. -/
def adjusted (p : T → S → ℝ) (π : S → ℝ) : T → S → ℝ :=
  fun t i => p t i / π i

private def supplies [DecidableEq S] (N : ℝ) (t : ℕ) (m c i : S) : ℝ :=
  if i = c then middle N t + 1 else if i = m then middle N t else 1

private def prices [DecidableEq S] (q : ℝ) (m c i : S) : ℝ :=
  if i = c then q else if i = m then 4 else 5

private theorem supplies_pos [DecidableEq S] {N : ℝ} (hN : 1 ≤ N) (t : ℕ) (m c i : S) :
    0 < supplies N t m c i := by
  have ht := middle_gt hN t
  unfold supplies
  split_ifs <;> linarith

private theorem prices_pos [DecidableEq S] {q : ℝ} (hq : 0 < q) (m c i : S) :
    0 < prices q m c i := by
  unfold prices
  split_ifs <;> linarith

private theorem roles_order [DecidableEq S] {N q : ℝ} (hN : 1 ≤ N) (hq : q < 4)
    (t : ℕ) (m c i j : S) (h : supplies N t m c j < supplies N t m c i) :
    prices q m c i < prices q m c j := by
  have ht := middle_gt hN t
  unfold supplies at h
  unfold prices
  split_ifs at * <;> linarith

/-- Theorem 8, sharpness. Choose any three distinct states. Additional states
duplicate the expensive state. Actual prices are identical over time and the
construction works for any prescribed positive belief vector. -/
theorem theorem8_sharp [Fintype H] {n : ℕ}
    (hne : 0 < Fintype.card H) (hlt : Fintype.card H < n)
    {e m c : S} (hem : e ≠ m) (hec : e ≠ c) (hmc : m ≠ c)
    {π : S → ℝ} (hπ : ∀ i, 0 < π i) :
    ∃ (p : S → ℝ) (w : Fin n → S → ℝ),
      (∀ i, 0 < p i) ∧ (∀ t i, 0 < w t i) ∧
      Ordered (adjusted (fun _ => p) π) w ∧
      ¬ Feasible H (adjusted (fun _ => p) π) w := by
  classical
  have hN : (1 : ℝ) ≤ Fintype.card H := by exact_mod_cast hne
  let w (t : Fin n) := supplies (Fintype.card H) t.val m c
  let p (i : S) := prices 1 m c i * π i
  have hadj : adjusted (fun _ : Fin n => p) π = fun _ => prices 1 m c := by
    funext t i
    exact mul_div_cancel_right₀ _ (hπ i).ne'
  refine ⟨p, w, fun i => mul_pos (prices_pos zero_lt_one m c i) (hπ i),
    fun t i => supplies_pos hN t.val m c i, ?_⟩
  rw [hadj]
  refine ⟨fun t i j h => roles_order hN (by norm_num : (1:ℝ) < 4) t.val m c i j h, ?_⟩
  refine scarcity hne hlt (fun _ => e) (fun _ => m) c ?_ ?_ ?_ ?_
  · intro t; simp [w, supplies, hec, hem]
  · intro t; simp [w, supplies, hmc]
  · intro t; simp [w, supplies]
  · intro r s hrs; norm_num [prices, hmc, hec, hem]

/-- Proposition 4. Every uniform belief vector passes (9). No fixed positive
vector of beliefs, normalized or otherwise, admits slope witnesses for the
whole sample. On the final date interchange the first two states and raise the
price of the third. Leftover states receive the expensive-state entries. -/
theorem proposition4 [Fintype H] {n : ℕ}
    (hne : 0 < Fintype.card H) (hlt : Fintype.card H < n)
    {a b c : S} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ (p w : Fin n → S → ℝ), (∀ t i, 0 < p t i) ∧ (∀ t i, 0 < w t i) ∧
      (∀ z : ℝ, 0 < z → Ordered (adjusted p (fun _ => z)) w) ∧
      ∀ π : S → ℝ, (∀ i, 0 < π i) → ¬ Feasible H (adjusted p π) w := by
  classical
  have hN : (1 : ℝ) ≤ Fintype.card H := by exact_mod_cast hne
  let first : Fin n := ⟨0, by omega⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  have first_ne : first ≠ last := by
    intro ht
    have := congrArg Fin.val ht
    dsimp [first, last] at this
    omega
  let m (t : Fin n) := if t = last then a else b
  let e (t : Fin n) := if t = last then b else a
  let q (t : Fin n) : ℝ := if t = last then 3 else 1
  let p (t : Fin n) := prices (q t) (m t) c
  let w (t : Fin n) := supplies (Fintype.card H) t.val (m t) c
  have hw1 (t : Fin n) : w t (e t) = 1 := by
    by_cases h : t = last <;> simp [w, supplies, e, m, h, hab, Ne.symm hab, hac, hbc]
  have hw2 (t : Fin n) : w t (m t) = middle (Fintype.card H) t.val := by
    by_cases h : t = last <;> simp [w, supplies, m, h, hac, hbc]
  have hw3 (t : Fin n) : w t c = middle (Fintype.card H) t.val + 1 := by
    simp [w, supplies]
  refine ⟨p, w, fun t i => prices_pos (q := q t) ?_ (m t) c i,
    fun t i => supplies_pos hN t.val (m t) c i, ?_, ?_⟩
  · unfold q; split <;> norm_num
  · intro z hz t i j h
    apply div_lt_div_of_pos_right _ hz
    exact roles_order hN (by unfold q; split <;> norm_num : q t < 4) t.val (m t) c i j h
  · intro π hπ hf
    have ho := order_necessary hf
    have em (t : Fin n) : adjusted p π t (m t) < adjusted p π t (e t) := by
      apply ho
      rw [hw1, hw2]
      exact lt_of_le_of_lt hN (middle_gt hN _)
    have h1 := em first
    have h2 := em last
    have h3 : adjusted p π last c < adjusted p π last (e last) := by
      apply ho
      rw [hw1, hw3]
      linarith [middle_gt hN last.val]
    simp [adjusted, p, prices, e, m, q, first_ne, hab, Ne.symm hab, hac, hbc,
      div_eq_mul_inv] at h1 h2 h3
    refine scarcity hne hlt e m c hw1 hw2 hw3 ?_ hf
    intro r s hrs
    have hr : r ≠ last := by
      intro hr
      have h' : r.val < s.val := hrs
      rw [hr] at h'
      dsimp [last] at h'
      omega
    constructor
    · simp [adjusted, p, prices, q, m, hbc, hr, div_eq_mul_inv]
      linarith [inv_pos.mpr (hπ b)]
    · by_cases hs : s = last <;>
        simp [adjusted, p, prices, q, e, m, hab, Ne.symm hab, hac, hbc, hs, div_eq_mul_inv] <;>
        linarith [inv_pos.mpr (hπ a), inv_pos.mpr (hπ b)]

end

end Equilibrium.CommonBeliefs
