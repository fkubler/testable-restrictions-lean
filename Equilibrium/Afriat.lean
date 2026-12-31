import Equilibrium.Pairs
import Mathlib.Data.Fintype.Prod
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Lattice

/-! Appendix P.1. Afriat's theorem for finite observations. A closed formula
using counts of predecessors replaces the induction over components. -/

noncomputable section
namespace Equilibrium
open scoped Classical
variable {T X : Type*}

def Afriat (c : T → T → ℝ) :=
  ∃ v l : T → ℝ, (∀ t, 0 < l t) ∧
    ∀ i j, v j ≤ v i + l i * (c i j - c i i)

theorem garp_of_utility {c : T → T → ℝ} (v : T → ℝ)
    (weak : ∀ i j, c i j ≤ c i i → v j ≤ v i)
    (strong : ∀ i j, c i j < c i i → v j < v i) : GARP c := by
  intro s n h
  have fall (k : ℕ) (hk : k ≤ n) : v (s k) ≤ v (s 0) := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (weak _ _ (h k hk)).trans (ih (by omega))
  exact le_of_not_gt (fun h' => not_lt_of_ge (fall n le_rfl) (strong _ _ h'))

theorem Afriat.garp {c : T → T → ℝ} (h : Afriat c) : GARP c := by
  obtain ⟨v,l,pos,h⟩ := h
  apply garp_of_utility v
  · intro i j he
    exact (h i j).trans (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (pos i).le (sub_nonpos.mpr he)))
  · intro i j he
    exact (h i j).trans_lt (add_lt_of_neg_right _
      (mul_neg_of_pos_of_neg (pos i) (sub_neg.mpr he)))

private theorem reach_cost {c : T → T → ℝ} (hg : GARP c) {i j : T}
    (h : Relation.ReflTransGen (fun i j => c i j ≤ c i i) i j) :
    c j j ≤ c j i := by
  have path : ∃ (s : ℕ → T) (n : ℕ), s 0 = i ∧ s n = j ∧
      Path (fun i j => c i j ≤ c i i) s n := by
    clear hg
    induction h with
    | refl => exact ⟨fun _ => i,0,rfl,rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | @tail a b _ hab ih =>
      obtain ⟨s,n,h0,h1,hs⟩ := ih
      refine ⟨fun k => if k ≤ n then s k else b,n+1,by simpa,by simp,?_⟩
      intro k hk
      dsimp only
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with ht|ht
      · rw [if_pos ht.le, if_pos (show k+1 ≤ n by omega)]
        exact hs k ht
      · subst k
        simpa [h1] using hab
  obtain ⟨s,n,rfl,rfl,hs⟩ := path
  exact hg s n hs

variable [Fintype T]

private theorem upper (f : T → ℝ) : ∃ b : ℝ, 1 < b ∧ ∀ t, f t < b := by
  obtain ⟨b,hb,h⟩ := (insert (1 : ℝ) (Finset.univ.image f)).exists_max_image id
    (Finset.insert_nonempty _ _)
  exact ⟨b+1,lt_of_le_of_lt (h 1 (by simp)) (lt_add_one _), fun i =>
    lt_of_le_of_lt (h (f i) (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem f (Finset.mem_univ _)))) (lt_add_one _)⟩

/-- Claim P.4. No graph sorting, distinctness or general-position assumptions. -/
theorem garp_iff_afriat (c : T → T → ℝ) : GARP c ↔ Afriat c := by
  refine ⟨fun hg => ?_, Afriat.garp⟩
  let R := Relation.ReflTransGen (fun i j => c i j ≤ c i i)
  let pred (i : T) := Finset.univ.filter (fun t => R t i)
  let d (i : T) := (pred i).card
  have mon {i j : T} (h : c i j ≤ c i i) : pred i ⊆ pred j := by
    intro k hk
    have hr : R k i := (Finset.mem_filter.mp hk).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr.tail h⟩
  have strict {i j : T} (h : c i j < c i i) : d i < d j := by
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset (mon h.le)).mpr ⟨j,?_,?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Relation.ReflTransGen.refl⟩
    · intro he
      have hh : R j i := (Finset.mem_filter.mp he).2
      exact not_lt_of_ge (reach_cost hg hh) h
  obtain ⟨B,hB,hb⟩ := upper (fun p : T × T => 1 / (c p.1 p.2 - c p.1 p.1))
  obtain ⟨M,hM,hm⟩ := upper (fun p : T × T => 1 - B * (c p.1 p.2 - c p.1 p.1))
  have hB' : 0 < B := by linarith
  have hM' : 0 < M := by linarith
  refine ⟨fun i => -(M ^ d i),fun i => M ^ d i * B,
    fun i => mul_pos (pow_pos hM' _) hB', ?_⟩
  intro i j
  dsimp only
  have hpow : 0 < M ^ d i := pow_pos hM' _
  rcases lt_trichotomy (c i j) (c i i) with h|h|h
  · have a := pow_le_pow_right₀ hM.le (show d i + 1 ≤ d j from strict h)
    rw [pow_succ] at a
    have e : 1 - B * (c i j - c i i) < M := hm (i,j)
    linarith only [a,mul_lt_mul_of_pos_left e hpow]
  · have a := pow_le_pow_right₀ hM.le (show d i ≤ d j from Finset.card_le_card (mon h.le))
    rw [h,sub_self,mul_zero,add_zero]
    exact neg_le_neg a
  · have e : 1 < B * (c i j - c i i) :=
      (div_lt_iff₀ (sub_pos.mpr h)).mp (hb (i,j))
    linarith only [mul_lt_mul_of_pos_left e hpow, pow_pos hM' (d j)]


variable [Preorder X] [TopologicalSpace X]

/-- Prices enter through linear expenditure maps. The mixing operation is
the usual convex combination, passed explicitly to work in any dimension. -/
structure Budgets (T X : Type*) [Preorder X] [TopologicalSpace X] where
  domain : Set X
  mix : ℝ → X → X → X
  cost : T → X → ℝ
  cont : ∀ i, Continuous (cost i)
  mono : ∀ i, StrictMonoOn (cost i) domain
  linear : ∀ i a x y, cost i (mix a x y) = a * cost i x + (1-a) * cost i y
  slack : ∀ i x y, x ∈ domain → cost i x < cost i y →
    ∃ z ∈ domain, x < z ∧ cost i z ≤ cost i y

def Budgets.Rational (D : Budgets T X) (x : T → X) : Prop :=
  ∃ U : X → ℝ, ContinuousOn U D.domain ∧ StrictMonoOn U D.domain ∧
    (∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ y ∈ D.domain, ∀ z ∈ D.domain,
      a * U y + (1-a) * U z ≤ U (D.mix a y z)) ∧
    ∀ i, ∀ y ∈ D.domain, D.cost i y ≤ D.cost i (x i) → U y ≤ U (x i)

/-- Claim P.5. The constructed utility is continuous and concave on the
entire consumption domain and maximizes at the observed choices. -/
theorem rational_iff_garp [Nonempty T] (D : Budgets T X) (x : T → X)
    (hx : ∀ t, x t ∈ D.domain) :
    D.Rational x ↔ GARP (fun i j => D.cost i (x j)) := by
  constructor
  · rintro ⟨U,_,hm,_,ho⟩
    refine garp_of_utility (fun i => U (x i)) (fun i j h => ho i _ (hx j) h) ?_
    intro i j h
    obtain ⟨z,hz,hlt,hc⟩ := D.slack i (x j) (x i) (hx j) h
    exact (hm (hx j) hz hlt).trans_le (ho i z hz hc)
  · intro hg
    obtain ⟨v,l,hl,ha⟩ := (garp_iff_afriat _).mp hg
    let F (i : T) (y : X) := v i + l i * (D.cost i y - D.cost i (x i))
    let U (y : X) := Finset.univ.inf' Finset.univ_nonempty (fun i => F i y)
    have bound (i : T) (y : X) : U y ≤ F i y :=
      Finset.inf'_le (fun j => F j y) (Finset.mem_univ i)
    have att (y : X) : ∃ i, U y = F i y := by
      obtain ⟨i,_,he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => F i y)
      exact ⟨i,he⟩
    refine ⟨U, ?_, ?_, ?_, ?_⟩
    · have hcont : Continuous U := by
        apply Continuous.finset_inf'_apply (f := F)
        intro i _
        exact continuous_const.add (continuous_const.mul
          ((D.cont i).sub continuous_const))
      exact hcont.continuousOn
    · intro y hy z hz hyz
      obtain ⟨i,hi⟩ := att z
      rw [hi]
      exact (bound i y).trans_lt (add_lt_add_left
        (mul_lt_mul_of_pos_left (sub_lt_sub_right (D.mono i hy hz hyz) _) (hl i)) _)
    · intro a h₀ h₁ y _ z _
      obtain ⟨i,hi⟩ := att (D.mix a y z)
      rw [hi]
      apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (bound i y) h₀)
        (mul_le_mul_of_nonneg_left (bound i z) (sub_nonneg.mpr h₁)))
      unfold F
      rw [D.linear]
      exact le_of_eq (by ring)
    · intro i y _ h
      have hv : v i ≤ U (x i) := Finset.le_inf' _ _ (fun j _ => ha j i)
      exact (bound i y).trans ((add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos (hl i).le (sub_nonpos.mpr h))).trans hv)

end Equilibrium
