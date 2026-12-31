import Equilibrium.Supporting

/-!
# Appendix J. A common index for all labels

The quantity offsets and multiplier factors are those on pages 56–57.
Label zero records the inactive consumers. At each positive label all
uses in clauses have the same profile. Interpolating simultaneously across
all labels allows a single strictly concave index to support all bundles.
-/

namespace Equilibrium.Labels
noncomputable section
open Equilibrium.CommonBeliefs

inductive Profile where
  | inactive
  | t3
  | t5
  | tm
  | f
  deriving DecidableEq

def price (cl g : Bool) : ℝ := if g then 1 else if cl then 10 else 2

/-- Each row gives the two coordinates at variable and clause dates,
relative to the base 300k. For inactivity the base is zero. -/
def offset (p : Profile) (cl g : Bool) : ℝ :=
  match p with
  | .inactive => if cl then (if g then 4 else 1) else (if g then 3 else 2)
  | .t3 => if cl then (if g then 120 else 3) else (if g then 138 else 6)
  | .t5 => if cl then (if g then 100 else 5) else (if g then 138 else 6)
  | .tm => if cl then (if g then 170 else -2) else (if g then 138 else 6)
  | .f => if cl then (if g then 170 else -2) else (if g then 168 else -9)

def qty (k : ℕ) (p : Profile) (cl g : Bool) : ℝ := 300 * (k : ℝ) + offset p cl g

def factor (p : Profile) (cl : Bool) : ℝ :=
  if cl then
    match p with
    | .inactive | .tm => 1/2
    | .t3 | .t5 => 3/2
    | .f => 3/20
  else 1

def unitSlope (p : Profile) (cl g : Bool) := factor p cl * price cl g
def slope (k : ℕ) (p : Profile) (cl g : Bool) := unitSlope p cl g / (1000:ℝ)^k
def multiplier (k : ℕ) (p : Profile) (cl : Bool) := factor p cl / (1000:ℝ)^k

theorem slope_eq (k : ℕ) (p : Profile) (cl g : Bool) :
    slope k p cl g = multiplier k p cl * price cl g := by
  rw [slope,multiplier,unitSlope,div_mul_eq_mul_div]

theorem multiplier_pos (k : ℕ) (p : Profile) (cl : Bool) : 0 < multiplier k p cl := by
  refine div_pos ?_ (pow_pos (by norm_num) _)
  cases p <;> cases cl <;> norm_num [factor]

theorem bounds (p : Profile) (cl g : Bool) :
    (-9 : ℝ) ≤ offset p cl g ∧ offset p cl g ≤ 170 ∧
    (3/20 : ℝ) ≤ unitSlope p cl g ∧ unitSlope p cl g ≤ 15 := by
  cases p <;> cases cl <;> cases g <;> norm_num [offset,unitSlope,factor,price]

theorem pos (k : ℕ) (p : Profile) (cl g : Bool) : 0 < slope k p cl g := by
  exact div_pos (lt_of_lt_of_le (by norm_num) (bounds p cl g).2.2.1) (pow_pos (by norm_num) _)

set_option maxHeartbeats 1500000 in
theorem within_label (p : Profile) (cl g cl' g' : Bool) :
    offset p cl g < offset p cl' g' → unitSlope p cl' g' < unitSlope p cl g := by
  cases p <;> cases cl <;> cases g <;> cases cl' <;> cases g' <;>
    norm_num [offset,unitSlope,factor,price]

theorem positive_qty (P : ℕ → Profile) (h0 : P 0 = .inactive)
    (k : ℕ) (cl g : Bool) : 0 < qty k (P k) cl g := by
  rcases Nat.eq_zero_or_pos k with h|h
  · subst k
    rw [h0]
    cases cl <;> cases g <;> norm_num [qty,offset]
  · have hk : (1:ℝ) ≤ k := by exact_mod_cast h
    unfold qty
    linarith only [hk,(bounds (P k) cl g).1]

theorem across_qty {k l : ℕ} (h : k < l) (p q : Profile) (cl g cl' g' : Bool) :
    qty k p cl g < qty l q cl' g' := by
  have hk : (k : ℝ) + 1 ≤ l := by exact_mod_cast h
  unfold qty
  linarith only [hk,(bounds p cl g).2.1,(bounds q cl' g').1]

theorem across_slope {k l : ℕ} (h : k < l) (p q : Profile) (cl g cl' g' : Bool) :
    slope l q cl' g' < slope k p cl g := by
  have h₀ : (0 : ℝ) < 1000 := by norm_num
  have hk := pow_pos h₀ k
  have hl := pow_pos h₀ l
  have hgap := pow_le_pow_right₀ (a := (1000 : ℝ)) (by norm_num) (show k + 1 ≤ l from h)
  rw [pow_succ] at hgap
  unfold slope
  rw [div_lt_div_iff₀ hl hk]
  linarith only [hk,hgap,mul_le_mul_of_nonneg_right (bounds q cl' g').2.2.2 hk.le,
    mul_le_mul_of_nonneg_right (bounds p cl g).2.2.1 hl.le]

theorem ordered (P : ℕ → Profile) (k l : ℕ) (cl g cl' g' : Bool)
    (h : qty k (P k) cl g < qty l (P l) cl' g') :
    slope l (P l) cl' g' < slope k (P k) cl g := by
  rcases lt_trichotomy k l with hk|hk|hk
  · exact across_slope hk _ _ _ _ _ _
  · subst l
    have j : offset (P k) cl g < offset (P k) cl' g' := by unfold qty at h; linarith only [h]
    exact div_lt_div_of_pos_right (within_label _ _ _ _ _ j) (pow_pos (by norm_num) _)
  · exact False.elim (not_lt_of_ge (across_qty hk _ _ _ _ _ _).le h)


/-- The extra premise hpos records the intended coding of active labels.
The offset bounds actually work for all profiles at positive labels. -/
theorem index (P : ℕ → Profile) (h0 : P 0 = .inactive)
    (hpos : ∀ k, 0 < k → P k ≠ .inactive) (L : ℕ) :
    ∃ u : ℝ → ℝ, Bernoulli u ∧ ∀ k : ℕ, k ≤ L → ∀ cl : Bool,
      Optimal (price cl) (fun _ => 1) (qty k (P k) cl) (fun _ => u) := by
  have inactive (k : ℕ) : P k = .inactive ↔ k = 0 := by
    constructor
    · intro h
      exact Nat.eq_zero_of_not_pos (fun hk => hpos k hk h)
    · rintro rfl; exact h0
  let Q : Fin (L+1) × Bool × Bool → ℝ := fun i =>
    qty i.1.val (P i.1.val) i.2.1 i.2.2
  let S : Fin (L+1) × Bool × Bool → ℝ := fun i =>
    slope i.1.val (P i.1.val) i.2.1 i.2.2
  obtain ⟨u,hu,hs⟩ := interpolate (q := Q) (p := S)
    (fun i => (positive_qty P ((inactive 0).mpr rfl) i.1.val i.2.1 i.2.2).le)
    (fun i => pos i.1.val (P i.1.val) i.2.1 i.2.2)
    (fun i j => ordered P i.1.val j.1.val i.2.1 i.2.2 j.2.1 j.2.2)
  refine ⟨u,hu,?_⟩
  intro k hk cl
  refine support_optimal (fun _ => one_pos) (multiplier_pos k (P k) cl) ?_
  intro g y hy
  have b := hs (⟨k,Nat.lt_succ_of_le hk⟩,cl,g) y hy
  simpa only [Q,S,slope_eq,div_one] using b

end
end Equilibrium.Labels


/-! ## The added consumers for H greater than three -/

namespace Equilibrium.Labels
noncomputable section
open Equilibrium.CommonBeliefs

def extra (η : ℝ) (cl g : Bool) : ℝ := η * qty 0 .inactive cl g

lemma extra_bounds {η : ℝ} (he : 0 < η) (he' : 4*η < 1) (cl g : Bool) :
    0 < extra η cl g ∧ extra η cl g < 1 ∧ 50 ≤ 100 * slope 0 .inactive cl g := by
  cases cl <;> cases g <;> norm_num [extra,qty,offset,slope,unitSlope,factor,price] <;>
    constructor <;> linarith

lemma original_bounds (P : ℕ → Profile) (h0 : P 0 = .inactive) (k : ℕ) (cl g : Bool) :
    1 ≤ qty k (P k) cl g ∧ slope k (P k) cl g ≤ 15 := by
  constructor
  · rcases Nat.eq_zero_or_pos k with h|h
    · subst k
      rw [h0]
      cases cl <;> cases g <;> norm_num [qty,offset]
    · have hk : (1:ℝ) ≤ k := by exact_mod_cast h
      unfold qty
      linarith only [hk,(bounds (P k) cl g).1]
  · have hh : (1:ℝ) ≤ (1000:ℝ)^k := one_le_pow₀ (by norm_num)
    exact (div_le_iff₀ (by positivity : 0 < (1000:ℝ)^k)).mpr
      (by linarith only [hh,(bounds (P k) cl g).2.2.2])

/-- One index supports both the original bundles and arbitrarily many
copies of the small bundles. This works whenever 4η < 1. -/
theorem index_with_extras (P : ℕ → Profile) (h0 : P 0 = .inactive)
    (L : ℕ) {η : ℝ} (he : 0 < η) (he' : 4*η < 1) :
    ∃ u : ℝ → ℝ, Bernoulli u ∧
      (∀ k : ℕ, k ≤ L → ∀ cl : Bool,
        Optimal (price cl) (fun _ => 1) (qty k (P k) cl) (fun _ => u)) ∧
      ∀ cl : Bool, Optimal (price cl) (fun _ => 1) (extra η cl) (fun _ => u) := by
  let Q : Bool × Fin (L+1) × Bool × Bool → ℝ := fun i =>
    if i.1 then extra η i.2.2.1 i.2.2.2 else qty i.2.1.val (P i.2.1.val) i.2.2.1 i.2.2.2
  let S : Bool × Fin (L+1) × Bool × Bool → ℝ := fun i =>
    if i.1 then 100 * slope 0 .inactive i.2.2.1 i.2.2.2 else
      slope i.2.1.val (P i.2.1.val) i.2.2.1 i.2.2.2
  have hn : ∀ i, 0 ≤ Q i := by
    rintro ⟨e,k,c,g⟩
    cases e
    · exact (positive_qty P h0 k.val c g).le
    · exact (extra_bounds he he' c g).1.le
  have hp : ∀ i, 0 < S i := by
    rintro ⟨e,k,c,g⟩
    cases e
    · exact pos k.val (P k.val) c g
    · exact mul_pos (by norm_num) (pos 0 .inactive c g)
  have hc : ∀ i j, Q i < Q j → S j < S i := by
    rintro ⟨e,k,c,g⟩ ⟨f,l,d,h⟩
    cases e <;> cases f <;> simp only [Q,S,Bool.false_eq_true,if_false,if_true]
    · exact ordered P _ _ c g d h
    · intro r
      linarith only [r,(original_bounds P h0 k.val c g).1,(extra_bounds he he' d h).2.1]
    · intro _
      linarith only [(original_bounds P h0 l.val d h).2,(extra_bounds he he' c g).2.2]
    · intro r
      have j : offset .inactive c g < offset .inactive d h := by
        unfold extra qty at r
        by_contra! h'
        linarith only [r,mul_le_mul_of_nonneg_left h' he.le]
      have m := within_label _ _ _ _ _ j
      simp only [slope,pow_zero,div_one]
      linarith only [m]
  obtain ⟨u,hu,hs⟩ := interpolate hn hp hc
  refine ⟨u,hu,?_,?_⟩
  · intro k hk cl
    refine support_optimal (fun _ => one_pos) (multiplier_pos k (P k) cl) ?_
    intro g y hy
    have b := hs (false,⟨k,Nat.lt_succ_of_le hk⟩,cl,g) y hy
    simpa only [Q,S,Bool.false_eq_true,if_false,slope_eq,div_one] using b
  · intro cl
    refine support_optimal (fun _ => one_pos)
      (mul_pos (by norm_num : (0:ℝ) < 100) (multiplier_pos 0 .inactive cl)) ?_
    intro g y hy
    have b := hs (true,0,cl,g) y hy
    simpa only [Q,S,if_true,slope_eq,div_one,mul_assoc] using b

end
end Equilibrium.Labels

