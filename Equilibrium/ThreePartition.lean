import Equilibrium.Lines
import Mathlib.Data.Real.Archimedean

/-! Proposition 6, Appendix Q.1. Quantities are divided by M. Thus the
common first-good threshold is a_i and r = (M-t)/t. The first-good intercept
is (1+r)a_i. Within each pair, false means the odd date. -/
noncomputable section
namespace Equilibrium.ThreePartition
open scoped Classical
open Finset
variable {H K : Type*} [Fintype H] (a : H → ℕ)

def total : ℝ := ∑ h, (a h : ℝ)
def weight (P : Finset H) := ∑ h ∈ P, a h
def high (x : H → ℝ) : Finset H := univ.filter (fun h => (a h : ℝ) < x h)

def row (r W : ℝ) (x : H → ℝ) : Prop :=
  (∀ h, 0 ≤ x h ∧ x h ≤ (1+r)*a h) ∧ ∑ h, x h = W

theorem bounds {r W : ℝ} {x : H → ℝ} (hx : row a r W x) :
    (weight a (high a x) : ℝ) ≤ W ∧ W ≤ total a + r * weight a (high a x) := by
  rw [← hx.2]
  unfold weight high total
  rw [Nat.cast_sum,sum_filter,mul_sum,← sum_add_distrib]
  constructor
  · apply sum_le_sum
    intro i _
    split
    · exact le_of_lt (by assumption)
    · exact (hx.1 i).1
  · apply sum_le_sum
    intro i _
    split
    · linarith [(hx.1 i).2]
    · rename_i h
      simpa using le_of_not_gt h

/-- A single interpolation parameter clears the whole row. -/
theorem fill (ha : ∀ i, 0 < a i) (P : Finset H) {r W : ℝ} (hr : 0 < r)
    (lo : (weight a P : ℝ) < W) (hi : W < total a + r * weight a P) :
    ∃ x, row a r W x ∧ ∀ i, (i ∈ P → a i < x i) ∧ (i ∉ P → x i < a i) := by
  let L (i : H) : ℝ := if i ∈ P then a i else 0
  let U (i : H) : ℝ := a i + r * L i
  have ls : ∑ i, L i = (weight a P : ℝ) := by
    unfold L weight
    rw [sum_ite_mem,univ_inter,Nat.cast_sum]
  have us : ∑ i, U i = total a + r * weight a P := by
    unfold U total
    rw [sum_add_distrib,← mul_sum,ls]
  rw [← ls] at lo
  rw [← us] at hi
  let θ := (W - ∑ i, L i) / ((∑ i, U i) - ∑ i, L i)
  have dp := sub_pos.mpr (lo.trans hi)
  have hp : 0 < θ := div_pos (sub_pos.mpr lo) dp
  have ht : θ < 1 := (div_lt_one dp).mpr (by linarith)
  let x (i : H) := L i + θ * (U i - L i)
  have between (i : H) : L i < x i ∧ x i < U i := by
    have pos : 0 < (a i : ℝ) := by exact_mod_cast ha i
    have h : L i < U i := by
      unfold U L
      split
      · linarith [mul_pos hr pos]
      · linarith
    have k := sub_pos.mpr h
    unfold x
    constructor
    · linarith [mul_pos hp k]
    · linarith [mul_lt_mul_of_pos_right ht k]
  have c (i : H) := (between i).1
  have d (i : H) := (between i).2
  refine ⟨x,⟨?_,?_⟩,?_⟩
  · intro i
    have pos : 0 < (a i : ℝ) := by exact_mod_cast ha i
    specialize c i
    specialize d i
    unfold U at d
    unfold L at c d
    split at c <;> rename_i hh <;> simp [hh] at d <;>
      constructor <;> linarith [mul_pos hr pos]
  · unfold x
    rw [sum_add_distrib,← mul_sum,sum_sub_distrib]
    unfold θ
    rw [div_mul_cancel₀ _ dp.ne']
    ring
  · intro i
    specialize c i
    specialize d i
    constructor
    · intro he; simpa [L,he] using c
    · intro he; simpa [U,L,he] using d

variable [LinearOrder K]
abbrev Date (K : Type*) := K × Bool

def before (i j : Date K) := i.1 < j.1 ∨ (i.1 = j.1 ∧ i.2 = false ∧ j.2 = true)

structure Target (a : H → ℕ) (K : Type*) [LinearOrder K] where
  C : K → ℕ
  r : Date K → ℝ
  W : Date K → ℝ
  pos : ∀ t, 0 < r t
  interior : ∀ t, (C t.1 : ℝ) < W t ∧ W t < total a + r t * C t.1
  odd : ∀ k, W (k,false) < (C k : ℝ) + 1
  even : ∀ k, total a + r (k,true)*((C k : ℝ) - 1) < W (k,true)

variable {a} (D : Target a K)

def Nested : Prop :=
  ∃ P : K → Finset H, (∀ k, weight a (P k) = D.C k) ∧
    ∀ i j, i ≤ j → P j ⊆ P i

def Feasible : Prop :=
  ∃ x : Date K → H → ℝ, (∀ t, row a (D.r t) (D.W t) (x t)) ∧
    ∀ i j, before i j → ∀ h,
      ((a h : ℝ) ≤ x j h → a h ≤ x i h) ∧ ((a h : ℝ) < x j h → a h < x i h)

theorem chain_iff (ha : ∀ i, 0 < a i) : Feasible D ↔ Nested D := by
  constructor
  · rintro ⟨x,hx,he⟩
    have nested (i j : Date K) (h : before i j) : high a (x j) ⊆ high a (x i) := by
      intro k hk
      exact mem_filter.mpr ⟨mem_univ _,(he i j h k).2 (mem_filter.mp hk).2⟩
    refine ⟨fun k => high a (x (k,true)),?_,?_⟩
    · intro k
      have lo := (bounds a (hx (k,false))).1.trans_lt (D.odd k)
      have hi := (D.even k).trans_le (bounds a (hx (k,true))).2
      have hhi : (D.C k : ℝ) - 1 < weight a (high a (x (k,true))) :=
        lt_of_mul_lt_mul_left (lt_of_add_lt_add_left hi) (D.pos _).le
      have nlo : weight a (high a (x (k,false))) < D.C k + 1 := by exact_mod_cast lo
      have nhi : D.C k < weight a (high a (x (k,true))) + 1 := by
        exact_mod_cast (show (D.C k : ℝ) < (weight a (high a (x (k,true))) : ℝ) + 1 by linarith)
      have sub := nested (k,false) (k,true) (.inr ⟨rfl,rfl,rfl⟩)
      have hh : weight a (high a (x (k,true))) ≤ weight a (high a (x (k,false))) :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
      dsimp only; omega
    · intro i j h
      rcases lt_or_eq_of_le h with h|rfl
      · exact nested _ _ (.inl h)
      · exact Subset.rfl
  · rintro ⟨P,hP,hmono⟩
    have make (t : Date K) := fill a ha (P t.1) (W := D.W t) (D.pos t)
      (by rw [hP]; exact (D.interior t).1) (by rw [hP]; exact (D.interior t).2)
    choose x hx using make
    refine ⟨x,fun t => (hx t).1,?_⟩
    intro i j h k
    have hij := hmono i.1 j.1 (h.elim le_of_lt (fun he => he.1.le))
    have imp : (a k : ℝ) ≤ x j k → a k < x i k := by
      intro h'
      apply ((hx i).2 k).1
      apply hij
      apply Classical.byContradiction; intro hknot
      exact not_lt_of_ge h' (((hx j).2 k).2 hknot)
    exact ⟨fun h' => (imp h').le, fun h' => imp h'.le⟩


/-- The extra capacity r is the reciprocal of the normalized price. -/
def prices (i : Date K) := 1 / D.r i
def income (h : H) (i : Date K) := (prices D i + 1) * a h

theorem crossing {i j : Date K} (h : prices D i < prices D j) (k : H) :
    kappa (prices D) (income D k) i j = a k := by
  unfold kappa income
  apply (div_eq_iff (sub_pos.mpr h).ne').mpr
  ring

def MarketPass : Prop :=
  ∃ x : Date K → H → ℝ, (∀ t, row a (D.r t) (D.W t) (x t)) ∧
    ∀ h, GARP (cross (prices D) (income D h) (fun t => x t h))

/-- The paired-date economy passes exactly when the targets are realized
by nested sets. The order hypothesis identifies the dates with increasing
relative prices. -/
theorem proposition6 (ha : ∀ i, 0 < a i)
    (ord : ∀ i j, prices D i < prices D j ↔ before i j) :
    MarketPass D ↔ Nested D := by
  rw [← chain_iff D ha]
  apply exists_congr
  intro x
  apply and_congr_right
  intro _
  constructor
  · intro h i j hij k
    have hu := (tests_iff_garp _ _ _).mpr (h k) i j ((ord i j).mpr hij)
    rw [crossing D ((ord i j).mpr hij)] at hu
    exact hu
  · intro h k
    apply (tests_iff_garp _ _ _).mp
    intro i j hij
    rw [crossing D hij]
    exact h i j ((ord i j).mp hij) k

/-- Arithmetic used for the two consecutive supplies in Claim Q.2. The
first column is W before division by M. -/
def oddW (M S C t : ℝ) := M*S + (M-t)*((⌊M*(C-S)/(M-t)⌋ : ℝ) + 1)
def evenW (M S C t : ℝ) := M*S + (M-t)*((⌈M*C/t⌉ : ℝ) - 1)

theorem odd_pin {M S C t : ℝ} (ht : 0 < t) (hm : t < M) (hc : 0 < C) (hs : C+1 ≤ S) :
    C < oddW M S C t / M ∧ oddW M S C t / M < C + 1 ∧
      oddW M S C t / M < S + (M-t)/t*C := by
  have hp := sub_pos.mpr hm
  have mp := ht.trans hm
  have a := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (M*(C-S)/(M-t)))
  have b := (le_div_iff₀ hp).mp (Int.floor_le (M*(C-S)/(M-t)))
  have c : oddW M S C t / M < C + 1 := by
    apply (div_lt_iff₀ mp).mpr
    unfold oddW
    linarith
  refine ⟨?_,c,c.trans (hs.trans_lt (lt_add_of_pos_right _ (mul_pos (div_pos hp ht) hc)))⟩
  apply (lt_div_iff₀ mp).mpr
  unfold oddW
  linarith

theorem even_pin {M S C t : ℝ} (ht : 0 < t) (hm : t < M) (hc : 1 ≤ C) (hs : C < S) :
    C < evenW M S C t / M ∧ evenW M S C t / M < S + (M-t)/t*C ∧
      S + (M-t)/t*(C-1) < evenW M S C t / M := by
  have hp := sub_pos.mpr hm
  have mp := ht.trans hm
  have a : ((⌈M*C/t⌉ : ℝ)-1) * t < M*C := by
    apply (lt_div_iff₀ ht).mp
    linarith [Int.ceil_lt_add_one (M*C/t)]
  have b := (div_le_iff₀ ht).mp (Int.le_ceil (M*C/t))
  have cp : 0 ≤ (⌈M*C/t⌉ : ℝ)-1 := by
    apply nonneg_of_mul_nonneg_left _ ht
    linarith [mul_le_mul_of_nonneg_left hc mp.le]
  unfold evenW
  refine ⟨(lt_div_iff₀ mp).mpr ?_, (div_lt_iff₀ mp).mpr ?_, (lt_div_iff₀ mp).mpr ?_⟩
  · linarith [mul_nonneg hp.le cp, mul_lt_mul_of_pos_left hs mp]
  · field_simp [ht.ne']
    apply (lt_div_iff₀ ht).mpr
    linarith [mul_lt_mul_of_pos_left a hp]
  · field_simp [ht.ne']
    apply (div_lt_iff₀ ht).mpr
    linarith [mul_le_mul_of_nonneg_left b hp.le, mul_pos hp hp]

omit [Fintype H] in
/-- Every successive difference of target sets with weight gap B is a triple. -/
theorem triple {P Q : Finset H} (sub : Q ⊆ P) {B : ℕ} (hB : 0 < B)
    (hw : weight a P = weight a Q + B)
    (bounds : ∀ h, B < 4 * a h ∧ 2 * a h < B) :
    weight a (P \ Q) = B ∧ (P \ Q).card = 3 := by
  have eq : ∑ i ∈ P \ Q, a i = B := by
    unfold weight at hw
    have := sum_sdiff (f := a) sub
    omega
  have ne : (P \ Q).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at eq
    omega
  have below := sum_lt_sum_of_nonempty ne (fun i _ => (bounds i).1)
  have above := sum_lt_sum_of_nonempty ne (fun i _ => (bounds i).2)
  rw [sum_const, smul_eq_mul, ← mul_sum, eq] at below
  rw [sum_const, smul_eq_mul, ← mul_sum, eq] at above
  have h₁ := lt_of_mul_lt_mul_right below (Nat.zero_le B)
  have h₂ := lt_of_mul_lt_mul_right above (Nat.zero_le B)
  exact ⟨eq, by omega⟩

end Equilibrium.ThreePartition
