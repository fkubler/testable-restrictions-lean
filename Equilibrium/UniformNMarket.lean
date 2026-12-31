import Equilibrium.UniformNCore

/-! Theorem 9 with the explicit, tier-preserving integer labels. -/
namespace Equilibrium.Complexity.UniformN
noncomputable section
open Reductions Reduction N
open Equilibrium.Reductions.N.Large (level epsilon epsilon_bounds level_pos States People a b recover dimensions)
open Equilibrium.Reductions.N.Large.Q (block tiny height height_eq prob)
open CommonBeliefs Certificates

variable {v c : ℕ}

theorem big (g : Gr v c) : 200 * scale number g ≤ level (Cp v c) (Rw v c) := by
  unfold scale level
  rw [mul_comm,← pow_succ]
  apply pow_le_pow_right₀ (by norm_num)
  have h : number g < Fintype.card (Reductions.N.Group (Cp v c) (Rw v c)) := number_bound g
  omega

theorem small (k : ℕ) (g : Gr v c) : (k : ℝ) * epsilon (Cp v c) (Rw v c) k < 1 / scale number g := by
  have hp : 0 < scale number g := by unfold scale; positivity
  have h := big g
  have hh : 0 < level (Cp v c) (Rw v c) := by linarith
  unfold epsilon
  rw [← mul_div_assoc,div_lt_div_iff₀ (by positivity) hp]
  linarith [mul_le_mul_of_nonneg_left (show scale number g ≤ level (Cp v c) (Rw v c) by linarith)
    (Nat.cast_nonneg (α := ℝ) k)]

theorem scale_pos (g : Gr v c) : 0 < scale number g := by
  unfold scale
  positivity

theorem gap (F : Rw v c → Pos → Cp v c) (t : Node (Cp v c) (Rw v c)) :
    ∃ i, 2 * price F (scale number) t i ≤ price F (scale number) t .a ∧
       supply F (scale number) t i ≤ 13 := by
  have source : ∃ i, i ≠ Pos.a ∧ Large.tier (group F t i) < Large.tier (group F t .a) := by
    cases t with
    | anchor x => exact ⟨.c,by decide,by norm_num [group,Large.tier]⟩
    | partner i j => exact ⟨.b,by decide,by norm_num [group,Large.tier]⟩
    | occ i j => exact ⟨.b,by decide,by norm_num [group,Large.tier]⟩
  obtain ⟨i,hi,lt⟩ := source
  have pow : 200 * scale number (group F t i) ≤ scale number (group F t .a) := by
    unfold scale
    rw [mul_comm, ← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (earlier lt)
  have low : 1 ≤ scale number (group F t i) := one_le_pow₀ (by norm_num)
  refine ⟨i, ?_, ?_⟩
  · simp only [price,premium,if_neg hi,if_true]
    linarith
  · simp only [supply,if_neg hi]
    apply (div_le_iff₀ (scale_pos _)).mpr
    linarith

def mainP (F : Rw v c → Pos → Cp v c) (n : ℕ) :=
  Add.price (n := n) F (scale number) (level (Cp v c) (Rw v c))
def mainW (F : Rw v c → Pos → Cp v c) (n : ℕ) :=
  Add.supply (n := n) F (scale number) (level (Cp v c) (Rw v c))
def prices (F : Rw v c → Pos → Cp v c) (k n : ℕ) :=
  Sum.elim (mainP F n) (extraP (a n) (b n) (Large.c n) k)
def stock (F : Rw v c → Pos → Cp v c) (k n : ℕ) :=
  Sum.elim (mainW F n) (extraW (a n) (b n) (Large.c n) k (epsilon (Cp v c) (Rw v c) k))

variable (F : Rw v c → Pos → Cp v c) (k n : ℕ)


theorem positive (t : Node (Cp v c) (Rw v c) ⊕ Fin k) (i : States n) :
    0 < prices F k n t i ∧ 0 < stock F k n t i := by
  cases t with
  | inl t => exact Add.positive scale_pos level_pos t i
  | inr j => exact ⟨extraP_pos _ _ _ _ j i,
      extraW_pos _ _ _ _ (epsilon_bounds k).1 j i⟩

theorem strict_order (t : Node (Cp v c) (Rw v c) ⊕ Fin k) (i j : States n) (ne : i ≠ j) :
    (prices F k n t i < prices F k n t j ∧ stock F k n t j < stock F k n t i) ∨
    (prices F k n t j < prices F k n t i ∧ stock F k n t i < stock F k n t j) := by
  cases t with
  | inl t => exact Add.strict_order scale_pos (separated number_inj) level_pos big t i j ne
  | inr t =>
    obtain ⟨he,hl⟩ := epsilon_bounds (X := Cp v c) (C := Rw v c) k
    have order := extra_order (a n) (b n) (Large.c n) k he hl t
    have inj := extraP_injective (a n) (b n) (Large.c n) k t
    rcases lt_or_gt_of_ne (inj.ne ne) with h|h
    · exact .inl ⟨h,(order i j).mpr h⟩
    · exact .inr ⟨h,(order j i).mpr h⟩

theorem feasibility :
    Feasible (People k) (prices F k n) (stock F k n) ↔ Satisfiable F := by
  obtain ⟨he,hl⟩ := epsilon_bounds (X := Cp v c) (C := Rw v c) k
  have hp (t i) : 0 < mainP F n t i := (positive F k n (.inl t) i).1
  constructor
  · rintro ⟨x,nn,clear,hs⟩
    have cheap (t) : ∃ i, 2 * mainP F n t i ≤ mainP F n t (a n) ∧ mainW F n t i ≤ 13 := by
      obtain ⟨i,h⟩ := gap F t
      exact ⟨.inl i,h⟩
    have hab : a n ≠ b n := by simp [a,b]
    have hac : a n ≠ Large.c n := by simp [a,Large.c]
    have hbc : b n ≠ Large.c n := by simp [b,Large.c]
    obtain ⟨f,inj,bd⟩ := CommonBeliefs.exclusion he hl hab hac hbc cheap hp x nn clear hs
    refine recover scale_pos (small k) (fun h t i => x h (.inl t) (.inl i))
      (fun h t i => nn _ _ _) (fun t i => clear (.inl t) (.inl i)) ?_ f inj bd
    intro h
    obtain ⟨u,hu,rule⟩ := hs h
    exact ⟨fun t => u (.inl t),fun t => hu _,fun t i s j =>
      rule (.inl t) (.inl i) (.inl s) (.inl j)⟩
  · intro hv
    have hq := extraP_pos (a n) (b n) (Large.c n) k
    have hw := extraW_pos (a n) (b n) (Large.c n) k he
    refine glue hp hq (Add.accept scale_pos (separated number_inj) level_pos big hv) ?_
    apply (theorem8_suff le_rfl hq (fun t i => (hw t i).le)).mpr
    exact fun t i j => (extra_order _ _ _ _ he hl t i j).mp

/-- Two plus k consumers and three plus n states. Uniform probabilities.
Both directions use actual expected utility maximization. -/
theorem signed_to_all_dimensions (G : Form v c) (k n : ℕ) :
    Rational (People k) (fun t i => prices (mono G) k n t i / Fintype.card (States n))
      (fun _ => 1 / Fintype.card (States n)) (stock (mono G) k n) ↔ Selection.ThreeSAT G := by
  letI : Nonempty (States n) := ⟨a n⟩
  exact (uniform_iff (fun t i => (positive (mono G) k n t i).1)).trans
    ((feasibility (mono G) k n).trans (monotone_iff G))

def raw : Day v c k → States n → ℚ
  | .inl t,.inl i => (if i = .a then 101/100 else 1) * 200^number (group F t i)
  | .inl _,.inr i => block (Cp v c) (Rw v c) * 200^i.val
  | .inr _,i => if i = a n then 5 else if i = b n then 4 else if i = Large.c n then 1
      else 6 + ((Fintype.equivFin _ i).val : ℚ)

def price (t : Day v c k) (i : States n) := raw F k n t i / Fintype.card (States n)

def supply : Day v c k → States n → ℚ
  | .inl t,.inl i => (if i = .a then 13 else 4) / 200^number (group F t i)
  | .inl _,.inr i => 4 / (block (Cp v c) (Rw v c) * 200^i.val)
  | .inr j,i => if i = a n then tiny (Cp v c) (Rw v c) k else if i = b n then height k j.val
      else if i = Large.c n then height k j.val + 1 else tiny (Cp v c) (Rw v c) k / (6 + (Fintype.equivFin _ i).val)

theorem cast_price (t : Day v c k) (i : States n) :
    reals (price F k n) t i = prices F k n t i / Fintype.card (States n) := by
  have eq : (raw F k n t i : ℝ) = prices F k n t i := by
    cases t with
    | inl t =>
      cases i with
      | inl i =>
        simp only [raw,prices,Sum.elim_inl,mainP,Add.price,Reductions.N.price,premium,scale]
        split <;> norm_num
      | inr i => simp [raw,prices,mainP,Add.price,Add.extra,block,level]
    | inr j =>
      simp only [raw,prices,Sum.elim_inr,extraP]
      split_ifs <;> push_cast <;> rfl
  simp only [reals,price,Rat.cast_div,Rat.cast_natCast,eq]

theorem cast_supply (t : Day v c k) (i : States n) :
    reals (supply F k n) t i = stock F k n t i := by
  cases t with
  | inl t =>
    cases i with
    | inl i =>
      simp only [reals,supply,stock,Sum.elim_inl,mainW,Add.supply,Reductions.N.supply,scale]
      split <;> norm_num
    | inr i => simp [reals,supply,stock,mainW,Add.supply,Add.extra,block,level]
  | inr j =>
    have et : (tiny (Cp v c) (Rw v c) k : ℝ) = epsilon (Cp v c) (Rw v c) k := by simp [tiny,block,epsilon,level]
    simp only [reals,supply,stock,Sum.elim_inr,extraW]
    split_ifs <;> push_cast <;> simp only [et,height_eq]
    rfl

theorem price_pos (t : Day v c k) (i : States n) : 0 < price F k n t i := by
  have hs : (0:ℝ) < Fintype.card (States n) := by rw [(dimensions k n).2]; positivity
  have h : 0 < reals (price F k n) t i := (cast_price F k n t i).symm ▸
    div_pos (positive F k n t i).1 hs
  unfold reals at h
  exact_mod_cast h

variable (G : Form v c) (k n : ℕ)

theorem signed :
    Selection.ThreeSAT G ↔ Rational (People k) (reals (price (mono G) k n))
      (fun i => (prob n i : ℝ)) (reals (supply (mono G) k n)) := by
  rw [show reals (price (mono G) k n) = _ from funext (fun t => funext (cast_price (mono G) k n t)),
      show reals (supply (mono G) k n) = _ from funext (fun t => funext (cast_supply (mono G) k n t))]
  simp only [prob,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
  exact (signed_to_all_dimensions G k n).symm

end
end Equilibrium.Complexity.UniformN
