import Equilibrium.Supporting
import Mathlib.Data.Fintype.Sum

/-!
# Combining populations with separate active dates

Every agent's choices on the other block are zero. Since all prices are
positive and the observations are finite, a single additional multiplier for
that agent makes every cross-block comparison valid, even with zero entries
in the original observations.
-/

namespace Equilibrium.CommonBeliefs

noncomputable section
open Finset

private theorem inactive_bound {T U S : Type} [Fintype T] [Fintype U] [Fintype S]
    (p : T → S → ℝ) {q : U → S → ℝ} (hq : ∀ t i, 0 < q t i) (μ : T → ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ t i u j, μ t * p t i < B * q u j := by
  classical
  let r (a : T × S × U × S) := μ a.1 * p a.1 a.2.1 / q a.2.2.1 a.2.2.2
  let s := insert 0 (univ.image r)
  have hn : s.Nonempty := ⟨0,mem_insert_self _ _⟩
  have hh (a) : r a ≤ s.max' hn :=
    le_max' s _ (mem_insert_of_mem (mem_image.mpr ⟨a,mem_univ _,rfl⟩))
  exact ⟨s.max' hn + 1,(le_max' s 0 (mem_insert_self _ _)).trans_lt (lt_add_one _),
    fun t i u j => (div_lt_iff₀ (hq u j)).mp ((hh (t,i,u,j)).trans_lt (lt_add_one _))⟩

private theorem pad_left {T U S : Type} [Fintype T] [Fintype U] [Fintype S]
    {p x : T → S → ℝ} {q : U → S → ℝ}
    (hq : ∀ t i, 0 < q t i) (hx : ∀ t i, 0 ≤ x t i) (hs : Supported p x) :
    Supported (Sum.elim p q) (Sum.elim x (fun _ _ => 0)) := by
  obtain ⟨μ,hμ,hm⟩ := hs
  obtain ⟨B,hB,h⟩ := inactive_bound p hq μ
  refine ⟨Sum.elim μ (fun _ => B),?_,?_⟩
  · rintro (t|t)
    · exact hμ t
    · exact hB
  · rintro (t|t) i (u|u) j hlt
    · exact hm t i u j hlt
    · exact h t i u j
    · exact ((not_lt_of_ge (hx u j)) hlt).elim
    · exact (lt_irrefl (0:ℝ) hlt).elim

private theorem pad_right {T U S : Type} [Fintype T] [Fintype U] [Fintype S]
    {p : T → S → ℝ} {q y : U → S → ℝ}
    (hp : ∀ t i, 0 < p t i) (hy : ∀ t i, 0 ≤ y t i) (hs : Supported q y) :
    Supported (Sum.elim p q) (Sum.elim (fun _ _ => 0) y) := by
  obtain ⟨μ,hμ,hm⟩ := hs
  obtain ⟨B,hB,h⟩ := inactive_bound q hp μ
  refine ⟨Sum.elim (fun _ => B) μ,?_,?_⟩
  · rintro (t|t)
    · exact hB
    · exact hμ t
  · rintro (t|t) i (u|u) j hlt
    · exact (lt_irrefl (0:ℝ) hlt).elim
    · exact ((not_lt_of_ge (hy u j)) hlt).elim
    · exact h t i u j
    · exact hm t i u j hlt

/-- Two independently feasible blocks give a single feasible panel with
fixed state-independent preferences for every member of either population. -/
theorem glue {H K T U S : Type} [Fintype H] [Fintype K] [Fintype T] [Fintype U] [Fintype S]
    {p w : T → S → ℝ} {q z : U → S → ℝ}
    (hp : ∀ t i, 0 < p t i) (hq : ∀ t i, 0 < q t i)
    (h : Feasible H p w) (g : Feasible K q z) :
    Feasible (H ⊕ K) (Sum.elim p q) (Sum.elim w z) := by
  obtain ⟨x,hx,hc,hs⟩ := h
  obtain ⟨y,hy,gc,gs⟩ := g
  let X : H ⊕ K → T ⊕ U → S → ℝ :=
    Sum.elim (fun a => Sum.elim (x a) (fun _ _ => 0))
      (fun a => Sum.elim (fun _ _ => 0) (y a))
  refine ⟨X,?_,?_,?_⟩
  · rintro (a|a) (t|t) i
    · exact hx a t i
    · exact le_rfl
    · exact le_rfl
    · exact hy a t i
  · rintro (t|t) i
    · simp [Fintype.sum_sum_type,X,hc]
    · simp [Fintype.sum_sum_type,X,gc]
  · rintro (a|a)
    · exact pad_left hq (hx a) (hs a)
    · exact pad_right hp (hy a) (gs a)

/-- Uniform common beliefs with prices rescaled to give exactly the input
adjusted prices. This recovers actual EU rationalization from a witness. -/
theorem uniform_iff {H T S : Type} [Fintype H] [Fintype T] [Fintype S] [Nonempty S]
    {p w : T → S → ℝ} (hp : ∀ t i, 0 < p t i) :
    Rational H (fun t i => p t i / Fintype.card S) (fun _ => 1 / Fintype.card S) w ↔
      Feasible H p w := by
  have hn : (0:ℝ) < Fintype.card S := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card S)
  have eq : adjusted (fun t i => p t i / Fintype.card S) (fun _ => 1 / Fintype.card S) = p := by
    funext t i
    unfold adjusted
    rw [div_div_div_cancel_right₀ hn.ne',div_one]
  rw [rational_iff (fun t i => div_pos (hp t i) hn) (fun _ => one_div_pos.mpr hn), eq]

end
end Equilibrium.CommonBeliefs
