import Equilibrium.ThreePartition
import Equilibrium.Certificates

/-!
# Appendix Q.1. Return to the economy with constant incomes

False denotes the first good. Scaling a normalized bundle by M multiplies
its cost at date i by M(M-t i). This row factor is positive and applies
equally to own and cross expenditures. The second market clears by the
sum of the individual budget identities.
-/

namespace Equilibrium.ThreePartition
noncomputable section
open Finset
open Reductions (vectorBudgets)

variable {H K : Type} [Fintype H] [LinearOrder K] {a : H → ℕ}
    (D : Target a K) (M : ℝ) (t : Date K → ℝ)

def actualPrice (i : Date K) : Bool → ℝ
  | false => t i
  | true => M - t i

def actualSupply (i : Date K) : Bool → ℝ
  | false => M * D.W i
  | true => (M^2 * total a - t i * (M * D.W i)) / (M-t i)

def fixedIncome (a : H → ℕ) (M : ℝ) (h : H) : ℝ := M^2 * a h

omit [LinearOrder K] in
theorem actualPrice_pos (ht : ∀ i, 0 < t i ∧ t i < M) (i : Date K) :
    ∀ b, 0 < actualPrice M t i b
  | false => (ht i).1
  | true => sub_pos.mpr (ht i).2

def expense (i : Date K) (z : Bool → ℝ) := ∑ b, actualPrice M t i b * z b

omit [LinearOrder K] in
theorem expense_eq (i : Date K) (z : Bool → ℝ) :
    expense M t i z = t i * z false + (M-t i) * z true := by
  unfold expense
  rw [show (univ : Finset Bool) = {false,true} by decide]
  simp [actualPrice]

/-- At every observation, quantities clear, budgets exhaust the specified
constant incomes and a single continuous, strictly monotone, concave
utility per agent rationalizes all choices. -/
def ConstantEquilibrium (ht : ∀ i, 0 < t i ∧ t i < M) : Prop :=
  ∃ z : H → Date K → Bool → ℝ,
    (∀ h i b, 0 ≤ z h i b) ∧
    (∀ i b, ∑ h, z h i b = actualSupply D M t i b) ∧
    (∀ h i, expense M t i (z h i) = fixedIncome a M h) ∧
    ∀ h, (vectorBudgets (actualPrice M t) (actualPrice_pos M t ht)).Rational (z h)

def liftBundle (x : Date K → H → ℝ) (h : H) (i : Date K) : Bool → ℝ
  | false => M * x i h
  | true => M * (income D h i - prices D i * x i h)

variable {M t} (hM : 0 < M) (ht : ∀ i, 0 < t i ∧ t i < M)
    (hr : ∀ i, D.r i = (M-t i)/t i)

include hr in
theorem price_ratio (i : Date K) : prices D i = t i / (M-t i) := by
  rw [prices, hr i, one_div, inv_div]

include hM in
theorem lift_nonneg_iff (x : Date K → H → ℝ) (i : Date K) (h : H) :
    (0 ≤ x i h ∧ x i h ≤ (1 + D.r i) * a h) ↔
      ∀ b, 0 ≤ liftBundle D M x h i b := by
  have pos : 0 < prices D i := div_pos one_pos (D.pos i)
  have lim : prices D i * ((1+D.r i)*a h) = income D h i := by
    unfold income prices
    field_simp [(D.pos i).ne']
  have bound : x i h ≤ (1+D.r i)*a h ↔
      0 ≤ income D h i - prices D i * x i h := by
    rw [sub_nonneg,← lim,mul_le_mul_left pos]
  rw [bound]
  constructor
  · intro hx b
    cases b
    · exact mul_nonneg hM.le hx.1
    · exact mul_nonneg hM.le hx.2
  · intro hx
    exact ⟨nonneg_of_mul_nonneg_right (hx false) hM, nonneg_of_mul_nonneg_right (hx true) hM⟩

include ht hr in
theorem lift_cost (x : Date K → H → ℝ) (h : H) (i j : Date K) :
    expense M t i (liftBundle D M x h j) =
      M * (M-t i) * cross (prices D) (income D h) (fun u => x u h) i j := by
  rw [expense_eq]
  simp only [cross,liftBundle,price_ratio D hr i]
  field_simp [(sub_pos.mpr (ht i).2).ne']
  ring

include ht hr in
theorem lift_bill (x : Date K → H → ℝ) (h : H) (i : Date K) :
    expense M t i (liftBundle D M x h i) = fixedIncome a M h := by
  rw [lift_cost D ht hr,own,income,price_ratio D hr,fixedIncome]
  field_simp [(sub_pos.mpr (ht i).2).ne']
  ring

include ht hr in
theorem lift_clears (x : Date K → H → ℝ) (hw : ∀ i, ∑ h, x i h = D.W i)
    (i : Date K) (b : Bool) :
    ∑ h, liftBundle D M x h i b = actualSupply D M t i b := by
  have first : ∑ h, liftBundle D M x h i false = M * D.W i := by
    simp only [liftBundle,← mul_sum,hw]
  cases b
  · exact first
  · have all := sum_congr (s₁:=univ) rfl (fun h _ => lift_bill D ht hr x h i)
    simp only [expense_eq,fixedIncome,sum_add_distrib,← mul_sum,first] at all
    rw [actualSupply,eq_div_iff (sub_pos.mpr (ht i).2).ne']
    unfold total
    linarith

include hM ht hr in
theorem lift_inverse (z : H → Date K → Bool → ℝ)
    (hb : ∀ h i, expense M t i (z h i) = fixedIncome a M h) :
    liftBundle D M (fun i h => z h i false / M) = z := by
  let x := fun i h => z h i false / M
  funext h i b
  have first : liftBundle D M x h i false = z h i false := mul_div_cancel₀ _ hM.ne'
  cases b
  · exact first
  · have e := (lift_bill D ht hr x h i).trans (hb h i).symm
    rw [expense_eq,expense_eq,first] at e
    exact mul_left_cancel₀ (sub_pos.mpr (ht i).2).ne' (add_left_cancel e)


private theorem garp_row_factor {T : Type} (c d : T → T → ℝ) (r : T → ℝ)
    (hp : ∀ i, 0 < r i) (he : ∀ i j, d i j = r i * c i j) :
    GARP c ↔ GARP d := by
  have cmp (i j k : T) : d i j ≤ d i k ↔ c i j ≤ c i k := by
    rw [he,he,mul_le_mul_left (hp i)]
  simp only [GARP,Path,cmp]

variable [Fintype K] [Nonempty (Date K)]

include hM ht hr in
theorem lift_utility (x : Date K → H → ℝ) (h : H)
    (nn : ∀ i b, 0 ≤ liftBundle D M x h i b) :
    GARP (cross (prices D) (income D h) (fun u => x u h)) ↔
      (vectorBudgets (actualPrice M t) (actualPrice_pos M t ht)).Rational
        (liftBundle D M x h) := by
  rw [rational_iff_garp _ _ nn]
  exact garp_row_factor _ _ (fun i => M * (M-t i))
    (fun i => mul_pos hM (sub_pos.mpr (ht i).2)) (lift_cost D ht hr x h)

include hM ht hr in
/-- Appendix Q.1 with the original prices, stocks and constant incomes.
There is no ordering or genericity assumption on the observed prices. -/
theorem constant_iff : MarketPass D ↔ ConstantEquilibrium D M t ht := by
  constructor
  · rintro ⟨x,hx,hg⟩
    have nonneg (h i) := (lift_nonneg_iff D hM x i h).mp ((hx i).1 h)
    exact ⟨liftBundle D M x,nonneg,lift_clears D ht hr x (fun i => (hx i).2),
      lift_bill D ht hr x,fun h => (lift_utility D hM ht hr x h (nonneg h)).mp (hg h)⟩
  · rintro ⟨z,nn,hw,hb,hu⟩
    let x := fun i h => z h i false / M
    have inv : liftBundle D M x = z := lift_inverse D hM ht hr z hb
    have nonneg (h i b) : 0 ≤ liftBundle D M x h i b := by rw [inv]; exact nn h i b
    refine ⟨x,fun i => ⟨fun h => (lift_nonneg_iff D hM x i h).mpr (nonneg h i),?_⟩,?_⟩
    · have eq : ∑ h, z h i false = M * D.W i := hw i false
      unfold x
      rw [← sum_div,eq,mul_div_cancel_left₀ _ hM.ne']
    · intro h
      apply (lift_utility D hM ht hr x h (nonneg h)).mpr
      rw [inv]
      exact hu h

end
end Equilibrium.ThreePartition
