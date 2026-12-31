import Equilibrium.Elimination

/-!
# Appendix O.2, Step 2

Decompose a walk into a rational product and an integer coefficient vector.
The closed-walk test is equivalent to inequalities (20) for reachable
positive-length entries with length bounded by the number of dates.
-/

namespace Equilibrium.Elimination

noncomputable section

open Finset
open Real (log)
variable {V S : Type*} [DecidableEq S]

def increment (i j k : S) : ℤ := (if k = j then 1 else 0) - (if k = i then 1 else 0)

def dot [Fintype S] (d : S → ℤ) (b : S → ℝ) : ℝ := ∑ k, (d k : ℝ) * b k

/-- All attainable entries before keeping the largest product per key. -/
inductive Entry (p : V → S → ℚ) (x : V → S → ℝ) :
    V → V → ℕ → (S → ℤ) → ℚ → Prop
  | start (t : V) : Entry p x t t 0 0 1
  | step {t r s : V} {n : ℕ} {d : S → ℤ} {R : ℚ} {i j : S} :
      Entry p x t r n d R → x s j < x r i →
        Entry p x t s (n+1) (d + increment i j) (R * (p r i / p s j))

variable {p : V → S → ℚ} {x : V → S → ℝ}
    {t r : V} {n : ℕ} {d : S → ℤ} {R : ℚ}

theorem Entry.positive (hp : ∀ t i, 0 < p t i) (h : Entry p x t r n d R) : 0 < R := by
  induction h with
  | start => exact zero_lt_one
  | step _ _ ih => exact mul_pos ih (div_pos (hp _ _) (hp _ _))

/-- Each exponent lies in [-n,n], so each has at most 2n+1 alternatives. -/
theorem Entry.bounds (h : Entry p x t r n d R) (k : S) :
    -(n:ℤ) ≤ d k ∧ d k ≤ (n:ℤ) := by
  induction h with
  | start => simp
  | step _ _ ih =>
    simp only [Pi.add_apply,increment]
    split_ifs <;> omega

omit [DecidableEq S] in
/-- Larger products dominate smaller ones after any common extension. -/
theorem dominates (hp : ∀ t i, 0 < p t i) {P Q : ℚ} (h : P ≤ Q)
    (r s : V) (i j : S) : P * (p r i / p s j) ≤ Q * (p r i / p s j) :=
  mul_le_mul_of_nonneg_right h (div_pos (hp r i) (hp s j)).le

variable [Fintype S]

private theorem dot_inc (d : S → ℤ) (i j : S) (b : S → ℝ) :
    dot (d + increment i j) b = dot d b + (b j - b i) := by
  unfold dot
  calc
    _ = ∑ k, ((d k : ℝ) * b k + ((if k=j then b k else 0) - (if k=i then b k else 0))) := by
      refine sum_congr rfl fun k _ => ?_
      simp only [Pi.add_apply,increment]
      split_ifs <;> push_cast <;> ring
    _ = _ := by rw [sum_add_distrib,sum_sub_distrib]; simp

private theorem score_step (hp : ∀ t i, 0 < p t i) (b : S → ℝ)
    (r s : V) (i j : S) (d : S → ℤ) (hR : 0 < R) :
    log (↑(R * (p r i / p s j)) : ℝ) + dot (d + increment i j) b =
      (log (R:ℝ) + dot d b) + logWeight (fun t i => (p t i : ℝ)) b r s (i,j) := by
  have hn : (0:ℝ) < R := by exact_mod_cast hR
  have hv : (0:ℝ) < (p r i:ℝ) / (p s j:ℝ) := by exact_mod_cast div_pos (hp r i) (hp s j)
  push_cast
  rw [Real.log_mul hn.ne' hv.ne',dot_inc]
  simp only [logWeight]
  ring

private theorem decode (hp : ∀ t i, 0 < p t i) (b : S → ℝ)
    (h : Entry p x t r n d R) (hn : 0 < n) :
    AddWalk (fun t r (a : S × S) => x r a.2 < x t a.1)
      (logWeight (fun t i => (p t i : ℝ)) b) t r (log (R:ℝ) + dot d b) := by
  induction h with
  | start => omega
  | @step r s n d R i j h hh ih =>
    rw [score_step hp b r s i j d (h.positive hp)]
    by_cases hz : n = 0
    · subst n
      cases h
      simp only [Rat.cast_one, Real.log_one, dot, Pi.zero_apply, Int.cast_zero, zero_mul,
        sum_const_zero, zero_add]
      exact .edge _ _ (i,j) hh
    · exact .join (ih (by omega)) (.edge _ _ (i,j) hh)

private theorem encode (hp : ∀ t i, 0 < p t i) (b : S → ℝ)
    {v : ℕ → V} {z : ℕ → ℝ}
    (h : Trace (fun t r (a : S × S) => x r a.2 < x t a.1)
      (logWeight (fun t i => (p t i : ℝ)) b) v z n) :
    ∃ d R, Entry p x (v 0) (v n) n d R ∧ z n - z 0 = log (R:ℝ) + dot d b := by
  induction n with
  | zero => exact ⟨0,1,.start _,by simp [dot]⟩
  | succ n ih =>
    obtain ⟨d,R,he,eq⟩ := ih (fun k hk => h k (by omega))
    obtain ⟨⟨i,j⟩,hij,hz⟩ := h n (Nat.lt_succ_self _)
    refine ⟨_,_,.step (i:=i) (j:=j) he hij,?_⟩
    rw [score_step hp b _ _ _ _ _ (he.positive hp), hz, ← eq]
    ring

/-- Equation (20) with the length bound and the integer-vector bound. -/
theorem equation20 [Fintype V] (hp : ∀ t i, 0 < p t i) (x : V → S → ℝ) (b : S → ℝ) :
    (∀ t c, AddWalk (fun t r (a : S × S) => x r a.2 < x t a.1)
        (logWeight (fun t i => (p t i : ℝ)) b) t t c → c < 0) ↔
    ∀ t n d R, 0 < n → n ≤ Fintype.card V →
      (∀ k, -(n:ℤ) ≤ d k ∧ d k ≤ (n:ℤ)) →
      Entry p x t t n d R → dot d b < -log (R:ℝ) := by
  constructor
  · intro hn t n d R h0 _ _ he
    linarith [hn _ _ (decode hp b he h0)]
  · intro h
    apply short_walks.mpr
    intro v z n h0 hv ht hvn
    obtain ⟨d,R,he,eq⟩ := encode hp b ht
    rw [hvn] at he
    linarith [h _ _ _ _ h0 hv he.bounds he]

end
end Equilibrium.Elimination
