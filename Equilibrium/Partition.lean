import Equilibrium.Base
import Equilibrium.Market

/-!
# Appendix Q. PARTITION with two goods and two dates

We prove both directions of Claim Q.1 for the *integer* data, after the
paper's scaling by eight. The two price vectors are (1,2) and (2,1).
A different allocation suffices in the forward construction. Each consumer
gets the same increment 2/n of each cheap good, in addition to eight times
their weight in the cheap good corresponding to their group. This avoids
division by total weight.

The theorem below is a correctness theorem for the explicit reduction.
It does not formalize the time bound, class membership, or the complexity
of the source problem.
-/

namespace Equilibrium.Partition
noncomputable section
open Finset

variable {n : ℕ}

/-- The input weights are positive natural numbers. -/
def total (a : Fin n → ℕ) := ∑ i, a i

def weight (a : Fin n → ℕ) (g : Fin n → Bool) :=
  ∑ i, if g i then a i else 0

def EqualPartition (a : Fin n → ℕ) : Prop :=
  ∃ g : Fin n → Bool, 2 * weight a g = total a

def other (g : Fin n → Bool) (i : Fin n) : Bool := !(g i)

lemma groups_add (a : Fin n → ℕ) (g : Fin n → Bool) :
    weight a g + weight a (other g) = total a := by
  rw [weight,weight,total,← sum_add_distrib]
  exact sum_congr rfl (fun i _ => by unfold other; cases g i <;> simp)

def X (a : Fin n → ℕ) : ℕ := 4 * total a + 2
def Y (a : Fin n → ℕ) : ℕ := 10 * total a - 1
def income (k : ℕ) : ℕ := 24 * k

lemma balance (a : Fin n → ℕ) (hn : 0 < n) (ha : ∀ i, 0 < a i) :
    X a + 2 * Y a = ∑ i, income (a i) := by
  have p : 0 < total a := by
    have le : a ⟨0,hn⟩ ≤ total a :=
      single_le_sum (f := a) (fun i _ => Nat.zero_le _) (mem_univ (⟨0,hn⟩ : Fin n))
    exact (ha _).trans_le le
  unfold X Y income
  rw [← mul_sum]
  change 4 * total a + 2 + 2 * (10 * total a - 1) = 24 * total a
  omega

/-- Purchases of one consumer are (u,y) at date 1 and (z,v) at date 2.
The last line excludes precisely a two-way affordability cycle with at
least one strict comparison. -/
def Individual (k : ℕ) (u y z v : ℝ) : Prop :=
  0 ≤ u ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ v ∧
  u + 2*y = income k ∧ 2*z + v = income k ∧
  ¬ (2*u + y ≤ income k ∧ z + 2*v ≤ income k ∧
    (2*u + y < income k ∨ z + 2*v < income k))

/-- Choices on budget lines obey both markets at each date. -/
def Equilibrium (a : Fin n → ℕ) : Prop :=
  ∃ u y z v : Fin n → ℝ, (∀ i, Individual (a i) (u i) (y i) (z i) (v i)) ∧
    (∑ i, u i) = X a ∧ (∑ i, y i) = Y a ∧ (∑ i, z i) = Y a ∧ (∑ i, v i) = X a

/-- The scaled version of (23). -/
theorem individual_iff (k : ℕ) (u y z v : ℝ) :
    Individual k u y z v ↔
    0 ≤ u ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ v ∧
    u + 2*y = income k ∧ 2*z + v = income k ∧
    (8*(k : ℝ) < u ∨ 8*(k : ℝ) < v ∨ (u = 8*(k : ℝ) ∧ v = 8*(k : ℝ))) := by
  unfold Individual income
  push_cast
  constructor
  · rintro ⟨l,m,n₀,o,p,q,h⟩
    refine ⟨l,m,n₀,o,p,q,?_⟩
    by_cases U : 8*(k : ℝ) < u
    · exact Or.inl U
    by_cases V : 8*(k : ℝ) < v
    · exact Or.inr (Or.inl V)
    have U' := le_of_not_gt U
    have V' := le_of_not_gt V
    right; right
    refine ⟨U'.antisymm (le_of_not_gt (fun e => h ⟨?_,?_,Or.inl ?_⟩)),
      V'.antisymm (le_of_not_gt (fun e => h ⟨?_,?_,Or.inr ?_⟩))⟩ <;> linarith
  · rintro ⟨l,m,n₀,o,p,q,h⟩
    refine ⟨l,m,n₀,o,p,q,?_⟩
    rintro ⟨f,g,j⟩
    rcases h with h|h|⟨h,i⟩ <;> rcases j with j|j <;> linarith

lemma weight_cast (a : Fin n → ℕ) (g : Fin n → Bool) :
    (∑ i, if g i then 8*(a i : ℝ) else 0) = 8*(weight a g : ℝ) := by
  unfold weight
  rw [Nat.cast_sum,mul_sum]
  exact sum_congr rfl (fun i _ => by cases g i <;> simp)

/-- The narrow interval excludes unequal integer groups even for odd totals. -/
lemma balance_forces_partition (a : Fin n → ℕ) (g : Fin n → Bool)
    (h : 8*(weight a g : ℝ) ≤ (X a : ℝ))
    (k : 8*(weight a (other g) : ℝ) ≤ (X a : ℝ)) :
    2 * weight a g = total a := by
  have j := groups_add a g
  have h' : 8 * weight a g ≤ X a := by exact_mod_cast h
  have k' : 8 * weight a (other g) ≤ X a := by exact_mod_cast k
  unfold X at h' k'
  omega

theorem extract {a : Fin n → ℕ} (h : Equilibrium a) : EqualPartition a := by
  classical
  obtain ⟨u,y,z,v,f,p,_,_,q⟩ := h
  let g : Fin n → Bool := fun i => decide (8*(a i : ℝ) ≤ u i)
  refine ⟨g,balance_forces_partition a g ?_ ?_⟩
  · rw [← weight_cast,← p]
    apply sum_le_sum
    intro i _
    by_cases e : 8*(a i : ℝ) ≤ u i
    · simp [g,e]
    · simpa [g,e] using (f i).1
  · rw [← weight_cast,← q]
    apply sum_le_sum
    intro i _
    by_cases e : 8*(a i : ℝ) ≤ u i
    · simpa [other,g,e] using (f i).2.2.2.1
    · have h' := ((individual_iff _ _ _ _ _).mp (f i)).2.2.2.2.2.2
      have l : 8*(a i : ℝ) ≤ v i := by
        rcases h' with j|j|⟨j,k⟩
        · exact False.elim (e j.le)
        · exact j.le
        · exact k.ge
      simpa [other,g,e] using l


/-- A common positive increment costs exactly two units in aggregate. -/
def inc (n : ℕ) : ℝ := 2 / n

lemma increment (hn : 0 < n) : 0 < inc n ∧ inc n ≤ 2 := by
  have n₀ : (0 : ℝ) < n := by exact_mod_cast hn
  have n₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨div_pos (by norm_num) n₀, (div_le_iff₀ n₀).mpr (by linarith only [n₁])⟩

def buy (a : Fin n → ℕ) (g : Fin n → Bool) (i : Fin n) :=
  (if g i then 8*(a i : ℝ) else 0) + inc n

def residual (a : Fin n → ℕ) (g : Fin n → Bool) (i : Fin n) :=
  ((income (a i) : ℝ) - buy a g i) / 2

lemma buy_bounds (a : Fin n → ℕ) (g : Fin n → Bool)
    (hn : 0 < n) (ha : ∀ i, 0 < a i) (i : Fin n) :
    0 ≤ buy a g i ∧ 0 ≤ residual a g i := by
  obtain ⟨p,q⟩ := increment hn
  have h : (1 : ℝ) ≤ a i := by exact_mod_cast ha i
  unfold residual income buy
  push_cast
  cases g i <;> simp only [Bool.false_eq_true, if_false, if_true] <;> constructor <;> linarith

lemma buy_total (a : Fin n → ℕ) (g : Fin n → Bool)
    (hn : 0 < n) (hg : 2 * weight a g = total a) :
    (∑ i, buy a g i) = (X a : ℝ) := by
  have n₀ : (0 : ℝ) < n := by exact_mod_cast hn
  have eq : 2*(weight a g : ℝ) = total a := by exact_mod_cast hg
  unfold buy
  rw [sum_add_distrib,weight_cast,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,inc,
    mul_div_cancel₀ _ n₀.ne']
  unfold X
  push_cast
  linarith only [eq]

lemma residual_total (a : Fin n → ℕ) (g : Fin n → Bool)
    (hn : 0 < n) (ha : ∀ i, 0 < a i) (hg : 2 * weight a g = total a) :
    (∑ i, residual a g i) = (Y a : ℝ) := by
  have bal : (X a : ℝ) + 2 * (Y a : ℝ) = ∑ i, (income (a i) : ℝ) := by
    exact_mod_cast balance a hn ha
  unfold residual
  rw [← sum_div,sum_sub_distrib,buy_total a g hn hg]
  linarith only [bal]

theorem construct {a : Fin n → ℕ} (hn : 0 < n) (ha : ∀ i, 0 < a i) (h : EqualPartition a) :
    Equilibrium a := by
  obtain ⟨g,hg⟩ := h
  have hf : 2 * weight a (other g) = total a := by
    have := groups_add a g
    omega
  refine ⟨buy a g,residual a g,residual a (other g),buy a (other g),?_,
    buy_total a g hn hg,residual_total a g hn ha hg,residual_total a (other g) hn ha hf,
    buy_total a (other g) hn hf⟩
  intro i
  obtain ⟨u,y⟩ := buy_bounds a g hn ha i
  obtain ⟨v,z⟩ := buy_bounds a (other g) hn ha i
  refine (individual_iff _ _ _ _ _).mpr ⟨u,y,z,v,?_,?_,?_⟩
  · unfold residual
    ring
  · unfold residual
    ring
  · have p := (increment hn).1
    unfold buy other
    cases g i
    · right; left
      simp only [Bool.not_false,if_true]
      linarith only [p]
    · left
      simp only [if_true]
      linarith only [p]

/-- Proposition 5, Claim Q.1. Exact reduction for every nonempty positive
integer input. The income and all four supplies in Equilibrium are integers. -/
theorem claimQ1 (a : Fin n → ℕ) (hn : 0 < n) (ha : ∀ i, 0 < a i) :
    Equilibrium a ↔ EqualPartition a :=
  ⟨extract,construct hn ha⟩

end
end Equilibrium.Partition


/-! ## Utility maximization for the constructed data -/

namespace Equilibrium.Partition
noncomputable section

/-- Normalize the first budget by dividing prices and income by two.
The second date is already normalized. -/
def budgets : Budgets Bool Bundle :=
  twoBudgets (fun t => if t then 2 else 1/2) (by intro t; cases t <;> norm_num)

def actions (u y z v : ℝ) : Bool → Bundle
  | false => (u,y)
  | true => (z,v)

def UtilityIndividual (k : ℕ) (u y z v : ℝ) : Prop :=
  0 ≤ u ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ v ∧
  u + 2*y = income k ∧ 2*z + v = income k ∧ budgets.Rational (actions u y z v)

lemma individual_utility (k : ℕ) (u y z v : ℝ) :
    UtilityIndividual k u y z v ↔ Individual k u y z v := by
  unfold UtilityIndividual Individual
  refine and_congr_right (fun hu => and_congr_right (fun hy => and_congr_right (fun hz =>
    and_congr_right (fun hv => and_congr_right (fun b₁ => and_congr_right (fun b₂ => ?_))))))
  have mem : ∀ t, actions u y z v t ∈ budgets.domain := by
    intro t; cases t
    · exact ⟨hu,hy⟩
    · exact ⟨hz,hv⟩
  rw [rational_iff_garp budgets _ mem,
    Pairs.garp_iff_pairwise (c := fun i j => budgets.cost i (actions u y z v j))
      (fun t : Bool => if t then (2:ℝ) else 1/2)
      (fun i => (actions u y z v i).1) (fun i => (actions u y z v i).2) (fun _ _ => rfl)]
  have eq :
      PairwiseGARP (fun i j => budgets.cost i (actions u y z v j)) ↔
      ((1/2*z + v ≤ 1/2*u + y → 2*z + v ≤ 2*u + y) ∧
       (2*u + y ≤ 2*z + v → 1/2*u + y ≤ 1/2*z + v)) := by
    simp [PairwiseGARP,Bool.forall_bool,budgets,twoBudgets,actions]
  rw [eq]
  constructor
  · rintro ⟨f,g⟩ ⟨a,b,c|c⟩
    · have h := f (by linarith only [b₁,b])
      linarith only [c,b₂,h]
    · have h := g (by linarith only [b₂,a])
      linarith only [c,b₁,h]
  · intro h
    constructor
    · intro l
      apply le_of_not_gt
      intro q
      exact h ⟨by linarith only [b₂,q], by linarith only [l,b₁],
        Or.inl (by linarith only [b₂,q])⟩
    · intro l
      apply le_of_not_gt
      intro q
      exact h ⟨by linarith only [b₂,l], by linarith only [q,b₁],
        Or.inr (by linarith only [b₁,q])⟩

def UtilityMarket {n : ℕ} (a : Fin n → ℕ) : Prop :=
  ∃ u y z v : Fin n → ℝ, (∀ i, UtilityIndividual (a i) (u i) (y i) (z i) (v i)) ∧
    (∑ i, u i) = X a ∧ (∑ i, y i) = Y a ∧ (∑ i, z i) = Y a ∧ (∑ i, v i) = X a

/-- Claim Q.1 including continuous, strictly increasing concave utilities
and the actual maximization conditions. -/
theorem claimQ1_utility {n : ℕ} (a : Fin n → ℕ) (hn : 0 < n) (ha : ∀ i, 0 < a i) :
    UtilityMarket a ↔ EqualPartition a := by
  rw [← claimQ1 a hn ha]
  simp only [UtilityMarket,Equilibrium,individual_utility]

end
end Equilibrium.Partition


/-! ## The rectangle algorithm in Appendix Q

Each input is a finite collection of nonempty rectangles. We retain all
endpoint flags, and merge duplicates by taking images in a finite set.
The correctness statement is independent of the chosen unit of measurement.
-/

namespace Equilibrium.Partition
noncomputable section
open scoped Classical
open Finset

structure Interval where
  l : ℝ
  r : ℝ
  left : Bool
  right : Bool
  le : l ≤ r
  valid : l = r → left = true ∧ right = true

namespace Interval

def Has (a : Interval) (x : ℝ) : Prop :=
  a.l ≤ x ∧ x ≤ a.r ∧ (x = a.l → a.left = true) ∧ (x = a.r → a.right = true)

def zero : Interval := ⟨0,0,true,true,le_refl _,fun _ => ⟨rfl,rfl⟩⟩

def add (a b : Interval) : Interval where
  l := a.l + b.l
  r := a.r + b.r
  left := a.left && b.left
  right := a.right && b.right
  le := add_le_add a.le b.le
  valid := by
    intro k
    obtain ⟨al,ar⟩ := a.valid (by linarith only [k,a.le,b.le])
    obtain ⟨bl,br⟩ := b.valid (by linarith only [k,a.le,b.le])
    simp [al,ar,bl,br]

theorem from_left {a : Interval} (ha : a.left = true) : a.Has a.l :=
  ⟨le_refl _,a.le,fun _ => ha,fun e => (a.valid e).2⟩

theorem from_right {a : Interval} (ha : a.right = true) : a.Has a.r :=
  ⟨a.le,le_refl _,fun e => (a.valid e.symm).1,fun _ => ha⟩

def mix (a : Interval) (t : ℝ) := a.l + t * (a.r - a.l)

theorem interpolate (a : Interval) {t : ℝ} (p : 0 < t) (q : t < 1) : a.Has (a.mix t) := by
  rcases a.le.eq_or_lt with h|h
  · have e : a.mix t = a.l := by simp [mix,h]
    rw [e]
    exact from_left (a.valid h).1
  · have l : a.l < a.mix t := by
      unfold mix
      exact lt_add_of_pos_right _ (mul_pos p (sub_pos.mpr h))
    have r : a.mix t < a.r := by
      unfold mix
      linarith only [mul_pos (sub_pos.mpr q) (sub_pos.mpr h)]
    exact ⟨l.le,r.le,fun e => False.elim (l.ne e.symm),fun e => False.elim (r.ne e)⟩

theorem add_iff (a b : Interval) (z : ℝ) :
    (a.add b).Has z ↔ ∃ x y, a.Has x ∧ b.Has y ∧ x+y = z := by
  simp only [Has,add,Bool.and_eq_true]
  constructor
  · rintro ⟨l,r,h,k⟩
    rcases l.eq_or_lt with p|p
    · obtain ⟨f,g⟩ := h p.symm
      exact ⟨a.l,b.l,from_left f,from_left g,p⟩
    rcases r.eq_or_lt with q|q
    · obtain ⟨f,g⟩ := k q
      exact ⟨a.r,b.r,from_right f,from_right g,q.symm⟩
    let u := z - (a.l + b.l)
    let v := a.r + b.r - (a.l + b.l)
    have pv : 0 < v := sub_pos.mpr (p.trans q)
    have pt : 0 < u / v := div_pos (sub_pos.mpr p) pv
    have qt : u / v < 1 := (div_lt_iff₀ pv).mpr (by unfold u v; linarith only [q])
    refine ⟨a.mix (u/v),b.mix (u/v),a.interpolate pt qt,b.interpolate pt qt,?_⟩
    have eq := div_mul_cancel₀ u pv.ne'
    unfold mix
    change u / v * (a.r + b.r - (a.l + b.l)) = z - (a.l + b.l) at eq
    linarith only [eq]
  · rintro ⟨x,y,⟨a₁,a₂,a₃,a₄⟩,⟨b₁,b₂,b₃,b₄⟩,rfl⟩
    refine ⟨add_le_add a₁ b₁,add_le_add a₂ b₂,fun h => ⟨a₃ ?_,b₃ ?_⟩,fun h => ⟨a₄ ?_,b₄ ?_⟩⟩
    all_goals linarith

end Interval

abbrev Rect := Interval × Interval

def Inside (R : Rect) (x y : ℝ) := R.1.Has x ∧ R.2.Has y
def plus (R S : Rect) : Rect := (R.1.add S.1,R.2.add S.2)

/-- A finite-state sum of sets of rectangles with duplicate elimination. -/
def states : List (Finset Rect) → Finset Rect
  | [] => {(Interval.zero,Interval.zero)}
  | A :: L => A.biUnion (fun R => (states L).image (plus R))

/-- The semantics picks a point from one rectangle per consumer. -/
def reachable : List (Finset Rect) → ℝ → ℝ → Prop
  | [], x, y => x = 0 ∧ y = 0
  | A :: L, x, y => ∃ R ∈ A, ∃ u v u' v', Inside R u v ∧
      reachable L u' v' ∧ u + u' = x ∧ v + v' = y

theorem states_iff (L : List (Finset Rect)) (x y : ℝ) :
    (∃ R ∈ states L, Inside R x y) ↔ reachable L x y := by
  induction L generalizing x y with
  | nil =>
    simp [states,reachable,Inside,Interval.zero,Interval.Has]
    constructor
    · rintro ⟨⟨p,q⟩,r,s⟩
      exact ⟨q.antisymm p,s.antisymm r⟩
    · rintro ⟨rfl,rfl⟩; exact ⟨⟨le_rfl,le_rfl⟩,le_rfl,le_rfl⟩
  | cons A L ih =>
    rw [states,reachable]
    constructor
    · rintro ⟨T,ht,h⟩
      obtain ⟨R,hr,h'⟩ := mem_biUnion.mp ht
      obtain ⟨S,hs,rfl⟩ := mem_image.mp h'
      obtain ⟨u,u',p,q,e⟩ := (Interval.add_iff R.1 S.1 x).mp h.1
      obtain ⟨v,v',r,s,f⟩ := (Interval.add_iff R.2 S.2 y).mp h.2
      exact ⟨R,hr,u,v,u',v',⟨p,r⟩,(ih u' v').mp ⟨S,hs,q,s⟩,e,f⟩
    · rintro ⟨R,hr,u,v,u',v',h,k,e,f⟩
      obtain ⟨S,hs,i,j⟩ := (ih u' v').mpr k
      exact ⟨plus R S,mem_biUnion.mpr ⟨R,hr,mem_image.mpr ⟨S,hs,rfl⟩⟩,
        (Interval.add_iff R.1 S.1 x).mpr ⟨u,u',h.1,i,e⟩,
        (Interval.add_iff R.2 S.2 y).mpr ⟨v,v',h.2,j,f⟩⟩


/-- Scaled endpoints and exact endpoint-inclusion flags. -/
def grid (M : ℕ) : Finset (ℝ × Bool) :=
  ((range (M+1)).image (fun n : ℕ => (n : ℝ))) ×ˢ (univ : Finset Bool)

def encode (a : Interval) := ((a.l,a.left),(a.r,a.right))

theorem encode_injective : Function.Injective encode := by
  rintro ⟨l,r,a,b,h,k⟩ ⟨l',r',a',b',h',k'⟩ e
  simp only [encode,Prod.mk.injEq] at e
  rcases e with ⟨⟨rfl,rfl⟩,rfl,rfl⟩
  rfl

/-- State-space bound from Appendix Q for any list of scaled rectangles.
The hypothesis says all scaled endpoints are integers between 0 and M. -/
theorem state_bound (L : List (Finset Rect)) (M : ℕ)
    (h : ∀ R ∈ states L, encode R.1 ∈ grid M ×ˢ grid M ∧ encode R.2 ∈ grid M ×ˢ grid M) :
    (states L).card ≤ 16 * (M+1)^4 := by
  let code := fun R : Rect => (encode R.1,encode R.2)
  have injective : Function.Injective code := by
    intro R S e
    exact Prod.ext (encode_injective (congrArg Prod.fst e)) (encode_injective (congrArg Prod.snd e))
  have sub : (states L).image code ⊆ (grid M ×ˢ grid M) ×ˢ (grid M ×ˢ grid M) := by
    intro i hi
    obtain ⟨R,hr,rfl⟩ := mem_image.mp hi
    exact mem_product.mpr (h R hr)
  have g : (grid M).card ≤ (M+1)*2 := by
    rw [grid,card_product,card_univ,Fintype.card_bool]
    exact Nat.mul_le_mul_right _ (card_image_le.trans (card_range _).le)
  rw [← card_image_of_injective (states L) injective]
  apply le_trans (card_le_card sub)
  rw [card_product,card_product]
  have gg := Nat.mul_le_mul g g
  exact (Nat.mul_le_mul gg gg).trans_eq (by ring)

end
end Equilibrium.Partition

