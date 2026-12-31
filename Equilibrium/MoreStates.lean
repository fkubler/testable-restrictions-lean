import Equilibrium.Reductions

/-!
# Appendix N.3, extra states for the two principal consumers

The extra states have distinct prices above the scale of the three main
states. A given extra state has the same price and total endowment at all
dates. Equal splitting creates ties, allowed by (7).
-/

namespace Equilibrium.Reductions.N.Add
open CommonBeliefs
noncomputable section

variable {X C : Type} {n : ℕ}

def extra (B : ℝ) (j : Fin n) : ℝ := B * 200 ^ j.val

def price (F : C → Pos → X) (P : Scale X C) (B : ℝ) (t : Node X C) : Pos ⊕ Fin n → ℝ
  | .inl i => N.price F P t i
  | .inr j => extra B j

def supply (F : C → Pos → X) (P : Scale X C) (B : ℝ) (t : Node X C) : Pos ⊕ Fin n → ℝ
  | .inl i => N.supply F P t i
  | .inr j => 4 / extra B j

def share (F : C → Pos → X) (P : Scale X C) (B : ℝ) (v : X → Bool) (h : Bool)
    (t : Node X C) : Pos ⊕ Fin n → ℝ
  | .inl i => N.share F P v h t i
  | .inr j => 2 / extra B j

variable {F : C → Pos → X} {P : Scale X C} {B : ℝ} {v : X → Bool}

theorem extra_pos (hb : 0 < B) (j : Fin n) : 0 < extra B j :=
  mul_pos hb (pow_pos (by norm_num) _)

theorem lower (hb : 0 < B) (j : Fin n) : B ≤ extra B j :=
  le_mul_of_one_le_right hb.le (one_le_pow₀ (by norm_num))

theorem step (hb : 0 < B) {i j : Fin n} (lt : i < j) : 200 * extra B i ≤ extra B j := by
  unfold extra
  rw [mul_left_comm,mul_comm (200:ℝ), ← pow_succ]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) lt) hb.le

theorem positive (hp : ∀ g, 0 < P g) (hb : 0 < B) (t : Node X C) (i : Pos ⊕ Fin n) :
    0 < price F P B t i ∧ 0 < supply F P B t i := by
  cases i with
  | inl i =>
    have p := hp (group F t i)
    simp only [price,supply,N.price,N.supply,premium]
    split <;> constructor <;> positivity
  | inr j => exact ⟨extra_pos hb _,div_pos (by norm_num) (extra_pos hb _)⟩

theorem before (hp : ∀ g, 0 < P g) (hb : 0 < B) (big : ∀ g, 200*P g ≤ B)
    (t : Node X C) (i : Pos) (j : Fin n) :
    N.price F P t i < extra B j ∧ 4 / extra B j < N.supply F P t i := by
  have p := hp (group F t i)
  have size := (big (group F t i)).trans (lower hb j)
  constructor
  · unfold N.price premium
    split <;> linarith
  · unfold N.supply
    rw [div_lt_div_iff₀ (extra_pos hb _) p]
    split <;> linarith

theorem later (hb : 0 < B) {i j : Fin n} (lt : i < j) :
    extra B i < extra B j ∧ 4 / extra B j < 4 / extra B i := by
  have less : extra B i < extra B j := by linarith [step hb lt,extra_pos hb i]
  exact ⟨less,div_lt_div_of_pos_left (by norm_num) (extra_pos hb i) less⟩

theorem strict_order (hp : ∀ g, 0 < P g) (sep : Separated P)
    (hb : 0 < B) (big : ∀ g, 200*P g ≤ B)
    (t : Node X C) (i j : Pos ⊕ Fin n) (ne : i ≠ j) :
    (price F P B t i < price F P B t j ∧ supply F P B t j < supply F P B t i) ∨
    (price F P B t j < price F P B t i ∧ supply F P B t i < supply F P B t j) := by
  rcases i with i|i <;> rcases j with j|j
  · exact (N.strict_order F hp sep t i j (fun e => ne (congrArg Sum.inl e))).2.2
  · exact .inl (before hp hb big _ _ _)
  · exact .inr (before hp hb big _ _ _)
  · rcases lt_or_gt_of_ne (show i ≠ j from fun e => ne (congrArg Sum.inr e)) with lt|lt
    · exact .inl (later hb lt)
    · exact .inr (later hb lt)


theorem small (hp : ∀ g, 0 < P g) (hb : 0 < B) (big : ∀ g, 200*P g ≤ B)
    (v : X → Bool) (h : Bool) (t : Node X C) (i : Pos) (s : Node X C) (j : Fin n) :
    2 / extra B j < N.share F P v h t i ∧
    (1 - d F v h t) * N.price F P t i < (1 - d F v h s) * extra B j := by
  have p := hp (group F t i)
  have size := (big (group F t i)).trans (lower hb j)
  have q := extra_pos hb j
  obtain ⟨⟨a,_⟩,⟨_,b⟩⟩ := limits i (d_range (F := F) (v := v) (h := h) (t := t))
  have hs : (0.7 : ℝ) ≤ 1 - d F v h s := by
    linarith [(d_range (F := F) (v := v) (h := h) (t := s)).2]
  constructor
  · unfold N.share
    rw [div_lt_div_iff₀ q p]
    linarith [mul_le_mul_of_nonneg_right a q.le]
  · unfold N.price
    unfold slope at b
    linarith [mul_le_mul_of_nonneg_right b p.le, mul_le_mul_of_nonneg_right hs q.le]

theorem later_share (hb : 0 < B) {i j : Fin n} (lt : i < j) (v : X → Bool) (h : Bool)
    (t s : Node X C) :
    2 / extra B j < 2 / extra B i ∧
    (1 - d F v h t) * extra B i < (1 - d F v h s) * extra B j := by
  have l := extra_pos hb i
  have u := extra_pos hb j
  have ht : 1 - d F v h t ≤ 1.3 := by
    linarith [(d_range (F := F) (v := v) (h := h) (t := t)).1]
  have hs : 0.7 ≤ 1 - d F v h s := by
    linarith [(d_range (F := F) (v := v) (h := h) (t := s)).2]
  exact ⟨div_lt_div_of_pos_left (by norm_num) l (later hb lt).1,
    by linarith [step hb lt,mul_le_mul_of_nonneg_right ht l.le,mul_le_mul_of_nonneg_right hs u.le]⟩

theorem original (hp : ∀ g, 0 < P g) (sep : Separated P) (hv : Satisfies F v)
    (h : Bool) (t : Node X C) (i : Pos) (s : Node X C) (j : Pos)
    (gt : N.share F P v h s j < N.share F P v h t i) :
    (1 - d F v h t) * N.price F P t i < (1 - d F v h s) * N.price F P s j := by
  unfold N.share at gt
  unfold N.price
  rw [← mul_assoc, ← mul_assoc]
  change slope i (d F v h t) * P (group F t i) < slope j (d F v h s) * P (group F s j)
  by_cases eq : group F t i = group F s j
  · rw [eq] at gt ⊢
    exact mul_lt_mul_of_pos_right (same_group hv eq h
      ((div_lt_div_iff_of_pos_right (hp _)).mp gt)) (hp _)
  rcases sep _ _ eq with lt | lt
  · exact (different (hp _) (hp _) lt d_range d_range).2
  · have hlt : amount i (d F v h t) / P (group F t i) <
        amount j (d F v h s) / P (group F s j) :=
      (different (hp _) (hp _) lt d_range d_range).1
    exact False.elim (lt_asymm gt hlt)


theorem supported (hp : ∀ g, 0 < P g) (sep : Separated P)
    (hb : 0 < B) (big : ∀ g, 200*P g ≤ B) (hv : Satisfies F v) (h : Bool) :
    Supported (price (n := n) F P B) (share F P B v h) := by
  refine ⟨fun t => 1-d F v h t, ?_, ?_⟩
  · intro t
    change 0 < 1 - d F v h t
    linarith [(d_range (F := F) (v := v) (h := h) (t := t)).2]
  · intro t i s j gt
    rcases i with i|i <;> rcases j with j|j
    · exact original hp sep hv h t i s j gt
    · exact (small hp hb big v h t i s j).2
    · exact (lt_asymm gt (small (F := F) hp hb big v h s j t i).1).elim
    · rcases lt_trichotomy i j with lt|eq|lt
      · exact (later_share hb lt v h t s).2
      · subst j; exact (lt_irrefl _ gt).elim
      · exact (lt_asymm gt (later_share (F := F) hb lt v h s t).1).elim

theorem share_pos (hp : ∀ g, 0 < P g) (hb : 0 < B) (v : X → Bool) (h : Bool)
    (t : Node X C) (i : Pos ⊕ Fin n) : 0 < share F P B v h t i := by
  cases i with
  | inl i =>
    have hq := (limits i (d_range (F := F) (v := v) (h := h) (t := t))).1.1
    exact div_pos (by linarith) (hp _)
  | inr j => exact div_pos (by norm_num) (extra_pos hb _)

theorem clears (F : C → Pos → X) (P : Scale X C) (B : ℝ) (v : X → Bool)
    (t : Node X C) (i : Pos ⊕ Fin n) :
    ∑ h, share F P B v h t i = supply F P B t i := by
  cases i with
  | inl i => exact N.clears P v t i
  | inr j =>
    rw [show (Finset.univ : Finset Bool) = {true,false} by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [share,supply]
    ring

/-- Two principal agents, with arbitrarily many additional states. -/
theorem accept (hp : ∀ g, 0 < P g) (sep : Separated P)
    (hb : 0 < B) (big : ∀ g, 200*P g ≤ B) :
    Satisfiable F → Feasible Bool (price (n := n) F P B) (supply F P B) := by
  rintro ⟨v,hv⟩
  exact ⟨share F P B v,fun h t i => (share_pos hp hb v h t i).le,
    clears F P B v, supported hp sep hb big hv⟩

end
end Equilibrium.Reductions.N.Add

