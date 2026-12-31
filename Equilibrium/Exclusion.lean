import Equilibrium.Supporting
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum

/-!
# Appendix N.3. Excluding the additional consumers

There are k added dates and k+2 people. On each added date someone
receives at least the average in the middle state. These people are
distinct and each takes at most e at every main own position.
-/

namespace Equilibrium.CommonBeliefs
noncomputable section
open scoped Classical
open Finset

variable {T S : Type} [Fintype S] {k : ℕ} {p w : T → S → ℝ} {a b c : S} {e : ℝ}

private def number (k : ℕ) : ℝ := Fintype.card (Bool ⊕ Fin k)

private theorem num_ge (k : ℕ) : 1 ≤ number k := by
  unfold number
  exact_mod_cast Fintype.card_pos (α := Bool ⊕ Fin k)

private theorem num_pos (k : ℕ) : 0 < number k := one_pos.trans_le (num_ge k)

/-- Supply in the second state of an added date. -/
def tier (k : ℕ) : ℕ → ℝ
  | 0 => number k * 14 + 1
  | j+1 => number k * (tier k j + 1) + 1

private theorem big (k j : ℕ) : number k * 13 < tier k j := by
  have n := num_ge k
  induction j with
  | zero => rw [tier]; linarith
  | succ j ih =>
    rw [tier]
    have h : 13 < tier k j := by linarith
    linarith only [mul_lt_mul_of_pos_left h (num_pos k),n]

private theorem spaced (k : ℕ) {i j : ℕ} (h : i < j) :
    number k * (tier k i + 1) < tier k j := by
  have hs : StrictMono (tier k) := by
    refine strictMono_nat_of_lt_succ (fun t => ?_)
    rw [tier]
    have t0 : 0 ≤ tier k t := by linarith only [big k t,num_ge k]
    linarith only [num_ge k,mul_nonneg (sub_nonneg.mpr (num_ge k)) t0]
  refine lt_of_lt_of_le ?_ (hs.monotone (show i+1 ≤ j from h))
  rw [tier]
  linarith

private def tailPrice (s : S) : ℝ := 6 + ((Fintype.equivFin S s).val : ℝ)

private theorem tail_high (s : S) : 5 < tailPrice s := by
  unfold tailPrice
  linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.equivFin S s).val]

private theorem tail_pos (s : S) : 0 < tailPrice s := by linarith only [tail_high s]
private theorem tail_low (s : S) (he : 0 < e) : e / tailPrice s < e := by
  apply (div_lt_iff₀ (tail_pos s)).mpr
  linarith only [he, mul_lt_mul_of_pos_left (tail_high s) he]

private theorem tail_iff (s t : S) (he : 0 < e) :
    e / tailPrice t < e / tailPrice s ↔ tailPrice s < tailPrice t := by
  constructor
  · intro h
    apply lt_of_not_ge
    intro k
    exact not_lt_of_ge (div_le_div_of_nonneg_left he.le (tail_pos t) k) h
  · exact div_lt_div_of_pos_left he (tail_pos s)

def extraP (a b c : S) (k : ℕ) (_j : Fin k) (s : S) : ℝ :=
  if s = a then 5 else if s = b then 4 else if s = c then 1 else tailPrice s

def extraW (a b c : S) (k : ℕ) (e : ℝ) (j : Fin k) (s : S) : ℝ :=
  if s = a then e else if s = b then tier k j.val else
    if s = c then tier k j.val + 1 else e / tailPrice s

theorem extraP_pos (a b c : S) (k : ℕ) (j : Fin k) (i : S) :
    0 < extraP a b c k j i := by
  unfold extraP
  split_ifs <;> first | norm_num1; done | exact tail_pos _

theorem extraW_pos (a b c : S) (k : ℕ) {e : ℝ} (he : 0 < e) (j : Fin k) (i : S) :
    0 < extraW a b c k e j i := by
  unfold extraW
  split_ifs
  · exact he
  · linarith only [big k j.val,num_ge k]
  · linarith only [big k j.val,num_ge k]
  · exact div_pos he (tail_pos _)

set_option maxHeartbeats 600000 in
theorem extra_order (a b c : S) (k : ℕ) {e : ℝ} (he : 0 < e) (he' : e < 1)
    (j : Fin k) (i l : S) :
    extraW a b c k e j i > extraW a b c k e j l ↔ extraP a b c k j i < extraP a b c k j l := by
  have mt : e < tier k j.val := by linarith only [num_ge k,big k j.val,he']
  have ia := tail_high i
  have ib := tail_low i he
  have la := tail_high l
  have lb := tail_low l he
  unfold extraW extraP
  split_ifs
  all_goals first | exact tail_iff i l he | (constructor <;> intro q <;> linarith only [mt,q,ia,ib,la,lb])

private theorem tail_inj : Function.Injective (tailPrice (S := S)) := by
  intro i l eq
  apply (Fintype.equivFin S).injective
  apply Fin.ext
  unfold tailPrice at eq
  have h := add_left_cancel eq
  exact_mod_cast h

theorem extraP_injective (a b c : S) (k : ℕ) (j : Fin k) :
    Function.Injective (extraP a b c k j) := by
  intro i l eq
  have ia := tail_high i
  have la := tail_high l
  unfold extraP at eq
  split_ifs at eq <;> first | exact tail_inj eq | (solve | subst_vars; rfl) | linarith only [eq,ia,la]

/-- Claim N.4, stated without a choice of designated consumers on main dates.
In fact no selected extra consumer can buy more than e in the own state
at any main date. -/
theorem exclusion (he : 0 < e) (he' : e < 1) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (gap : ∀ t, ∃ i, 2 * p t i ≤ p t a ∧ w t i ≤ 13)
    (hp : ∀ t i, 0 < p t i)
    (x : (Bool ⊕ Fin k) → (T ⊕ Fin k) → S → ℝ)
    (nonneg : ∀ h t i, 0 ≤ x h t i)
    (clearing : ∀ t i, ∑ h, x h t i = Sum.elim w (extraW a b c k e) t i)
    (support : ∀ h, Supported (Sum.elim p (extraP a b c k)) (x h)) :
    ∃ f : Fin k → (Bool ⊕ Fin k), Function.Injective f ∧
      ∀ t j, x (f j) (.inl t) a ≤ e := by
  have range_e : e ∈ Set.Ioo (0:ℝ) 13 := ⟨he,he'.trans (by norm_num)⟩
  have cap (h t i) : x h t i ≤ Sum.elim w (extraW a b c k e) t i := by
    rw [← clearing t i]
    exact single_le_sum (fun z _ => nonneg z t i) (mem_univ h)
  have pick (j : Fin k) : ∃ h, tier k j.val ≤ number k * x h (.inr j) b := by
    obtain ⟨h,_,hm⟩ := exists_max_image univ (fun h => x h (.inr j) b) univ_nonempty
    refine ⟨h, ?_⟩
    calc
      tier k j.val = ∑ h, x h (.inr j) b := by
        rw [clearing]
        simp [extraW,Ne.symm hab]
      _ ≤ ∑ _ : Bool ⊕ Fin k, x h (.inr j) b := sum_le_sum (fun z h' => hm z h')
      _ = _ := by simp [number]
  choose f hf using pick
  have high (j : Fin k) : 13 < x (f j) (.inr j) b :=
    lt_of_mul_lt_mul_left ((big k j.val).trans_le (hf j)) (num_pos k).le
  have low (h) (j : Fin k) : x h (.inr j) a ≤ e := by
    simpa [extraW] using cap h (.inr j) a
  have stop (i j : Fin k) (ij : i < j) (eq : f i = f j) : False := by
    have q₁ : x (f j) (.inr j) a < x (f j) (.inr i) b := by
      rw [← eq]
      exact (low (f i) j).trans_lt (range_e.2.trans (high i))
    have q₂ : x (f j) (.inr i) c < x (f j) (.inr j) b := by
      refine (cap (f j) (.inr i) c).trans_lt ?_
      have t : tier k i.val + 1 < x (f j) (.inr j) b :=
        lt_of_mul_lt_mul_left ((spaced k (show i.val < j.val from ij)).trans_le (hf j)) (num_pos k).le
      simpa [extraW,Ne.symm hac,Ne.symm hbc] using t
    obtain ⟨μ,hμ,r⟩ := support (f j)
    have r₁ := r (.inr i) b (.inr j) a q₁
    have r₂ := r (.inr j) b (.inr i) c q₂
    simp [extraP,Ne.symm hab,Ne.symm hac,Ne.symm hbc] at r₁ r₂
    linarith only [r₁,r₂,hμ (.inr j)]
  refine ⟨f,?_,?_⟩
  · intro i j eq
    rcases lt_trichotomy i j with u|u|u
    · exact False.elim (stop i j u eq)
    · exact u
    · exact False.elim (stop j i u eq.symm)
  · intro t j
    apply le_of_not_gt
    intro ha
    obtain ⟨i,hi,wi⟩ := gap t
    have qi : x (f j) (.inl t) i < x (f j) (.inr j) b :=
      lt_of_le_of_lt (show x (f j) (.inl t) i ≤ w t i from cap _ _ _) (wi.trans_lt (high j))
    obtain ⟨μ,hμ,r⟩ := support (f j)
    have r₁ := r (.inl t) a (.inr j) a ((low (f j) j).trans_lt ha)
    have r₂ := r (.inr j) b (.inl t) i qi
    simp [extraP,Ne.symm hab] at r₁ r₂
    linarith only [r₁,r₂,mul_le_mul_of_nonneg_left hi (hμ (.inl t)).le,
      mul_pos (hμ (.inl t)) (hp t i),hμ (.inr j)]

end
end Equilibrium.CommonBeliefs

