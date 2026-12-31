import Equilibrium.UniformK
import Equilibrium.Cases

/-!
# An explicitly ordered family of Appendix K economies

Only the exponent of two varies with the size or contents of the
formula. All other coefficients depend on fixed finite row and good
types and the numbers of additional agents and goods.
-/
namespace Equilibrium.Complexity.UniformK
noncomputable section
open CommonBeliefs Certificates Reductions K K.More
open scoped Classical
variable {v c : ℕ} (G : Form v c) {H L : Type}

private theorem units_cast (c : Class) (j : Pos) :
    (Encoded.units c j : ℝ) = total c j := by cases c <;> cases j <;> norm_num [Encoded.units,total]
private theorem income_cast (r : K.Row) :
    (Encoded.baseIncome r : ℝ) = income r := by cases r <;> norm_num [Encoded.baseIncome,income]
private theorem premium_cast (i : Pos) :
    (Encoded.premium i : ℝ) = mark i := by unfold Encoded.premium mark; split <;> norm_num


def exponent (t : Day v c) : Pos ⊕ L → ℕ
  | .inl i => 10*number (sector (Reduction.mono G) t (place t i))
  | .inr _ => 10*cap v c

theorem exponent_le (t : Day v c) (i : Pos ⊕ L) : exponent G t i ≤ 10*cap v c := by
  cases i with
  | inl i => exact Nat.mul_le_mul_left 10 (number_lt _).le
  | inr _ => exact le_rfl

def markup (t : Day v c) : Pos ⊕ L → ℚ
  | .inl i => Encoded.premium (place t i)
  | .inr _ => 1

def value (t : Day v c) : Pos ⊕ L → ℚ
  | .inl i => Encoded.units (K.use (row t) (place t i)) (place t i)
  | .inr _ => 40

def untaxed (t : Day v c) (i : Pos ⊕ L) := markup t i * 2^exponent G t i
def original (t : Day v c) (i : Pos ⊕ L) := value t i / untaxed G t i

theorem untaxed_cast (t : Day v c) (i : Pos ⊕ L) :
    (untaxed G t i : ℝ) = raw (Reduction.mono G) scale (ceiling v c) t i := by
  cases i <;> simp only [untaxed,markup,exponent,place_eq G,raw,K.price,K.priceAt,
    div_mul_cancel₀ _ (K.income_pos _).ne',scale,ceiling,Rat.cast_mul,Rat.cast_pow,
    premium_cast] <;> norm_num

theorem original_cast (t : Day v c) (i : Pos ⊕ L) :
    (original G t i : ℝ) = stock (Reduction.mono G) scale (ceiling v c) t i := by
  cases i <;> simp only [original,untaxed,markup,value,exponent,place_eq G,stock,
    K.supply,K.supplyAt,scale,ceiling,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,
    premium_cast,units_cast,kind_use] <;> norm_num

variable [Fintype H] [Fintype L]

def full (L : Type) [Fintype L] (t : Day v c) : ℚ :=
  Encoded.baseIncome (row t) + Fintype.card L * 20

def tiny (H L : Type) [Fintype H] [Fintype L] : ℚ :=
  1 / (100*(Fintype.card H + 2 : ℚ)*Fintype.card (Pos ⊕ L))

def prices (t : Day v c) (i : Pos ⊕ L) := untaxed G t i / full L t

def supplies (H : Type) [Fintype H] (t : Day v c) (i : Pos ⊕ L) :=
  original G t i + Fintype.card H * (tiny H L / untaxed G t i)

def incomes (L : Type) [Fintype L] (h : Bool ⊕ H) (t : Day v c) : ℚ :=
  match h with
  | .inl _ => 1
  | .inr _ => Fintype.card (Pos ⊕ L) * tiny H L / full L t

def weights (eu : Bool) (_t : Day v c) (_i : Pos ⊕ L) : ℚ :=
  if eu then 1 / Fintype.card (Pos ⊕ L) else 1

private theorem full_cast (t : Day v c) :
    (full L t : ℝ) = budgetAt L t := by
  simp [full,budgetAt,income_cast]

private theorem tiny_cast : (tiny H L : ℝ) = ε H L := by
  simp [tiny,ε]

theorem prices_cast (t : Day v c) (i : Pos ⊕ L) :
    (prices G t i : ℝ) = newPrice (Reduction.mono G) scale (ceiling v c) t i := by
  simp only [prices,newPrice,Rat.cast_div,untaxed_cast,full_cast]

theorem supplies_cast (t : Day v c) (i : Pos ⊕ L) :
    (supplies G H t i : ℝ) = supplyAll H (Reduction.mono G) scale (ceiling v c) t i := by
  simp only [supplies,supplyAll,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,
    Rat.cast_div,original_cast,tiny_cast,untaxed_cast]

theorem incomes_cast (h : Bool ⊕ H) (t : Day v c) :
    (incomes L h t : ℝ) = wealth L t h := by
  cases h <;> simp [incomes,wealth,tiny_cast,full_cast]

theorem price_pos_q (t : Day v c) (i : Pos ⊕ L) : 0 < prices G t i := by
  have h : 0 < (prices G t i : ℝ) := by
    rw [prices_cast]
    exact price_pos_all scale_pos (ceiling_pos _ _) _ _
  exact_mod_cast h

theorem weights_pos (eu : Bool) (t : Day v c) (i : Pos ⊕ L) : 0 < weights eu t i := by
  have hc : 0 < Fintype.card (Pos ⊕ L) := by
    rw [Fintype.card_sum,Reduction.pos_card]
    omega
  unfold weights
  split <;> positivity


private theorem relax {u : ℝ → ℝ} (h : Bernoulli u) : IncreasingConcave u :=
  ⟨h.1,h.2.1,h.2.2.concaveOn⟩

private theorem index_iff {T S : Type} [Fintype S] [Nonempty S] (p π : T → S → ℚ)
    (eu strict : Bool) (x : T → S → ℝ) :
    Individual p π eu strict x ↔
      ∃ u : S → ℝ → ℝ, (∀ i, IncreasingConcave (u i)) ∧
        (strict = true → ∀ i, Bernoulli (u i)) ∧ (eu = true → ∀ i j, u i = u j) ∧
        ∀ t, Optimal (reals p t) (reals π t) (x t) u := by
  let j := Classical.arbitrary S
  cases eu <;> cases strict
  · simp [Individual]
  · constructor
    · rintro ⟨u,h,ho⟩
      exact ⟨u,fun i => relax (h i),fun _ => h,by simp,ho⟩
    · rintro ⟨u,_,h,_,ho⟩
      exact ⟨u,h rfl,ho⟩
  · constructor
    · rintro ⟨u,h,ho⟩
      exact ⟨fun _ => u,fun _ => h,by simp,fun _ _ _ => rfl,ho⟩
    · rintro ⟨u,h,_,he,ho⟩
      have eq : (fun _ : S => u j) = u := funext (he rfl j)
      exact ⟨u j,h j,by rw [eq]; exact ho⟩
  · constructor
    · rintro ⟨u,h,ho⟩
      exact ⟨fun _ => u,fun _ => relax h,fun _ _ => h,fun _ _ _ => rfl,ho⟩
    · rintro ⟨u,_,h,he,ho⟩
      have eq : (fun _ : S => u j) = u := funext (he rfl j)
      exact ⟨u j,h rfl j,by rw [eq]; exact ho⟩

def priceWeight (L : Type) [Fintype L] (eu : Bool) : ℝ :=
  if eu then 1 / Fintype.card (Pos ⊕ L) else 1

private theorem weights_cast (eu : Bool) (t : Day v c) :
    reals (weights eu) t = fun _ : Pos ⊕ L => priceWeight L eu := by
  funext i
  cases eu <;> simp [reals,weights,priceWeight]

private theorem table_cast (t : Day v c) :
    reals (prices G) t =
      newPrice (Reduction.mono G) scale (ceiling v c) t (L := L) :=
  funext (prices_cast G t)

def accepts (H L : Type) [Fintype H] [Fintype L] (eu strict : Bool) : Prop :=
  Certificates.Separable (prices G (L:=L)) (supplies G H)
    (incomes (H:=H) L) (weights eu) eu strict

theorem accepts_iff (eu strict : Bool) :
    accepts G H L eu strict ↔ Rationalized H L (Reduction.mono G) scale (ceiling v c)
      (priceWeight L eu) (eu = true) (strict = true) := by
  letI : Nonempty (Pos ⊕ L) := ⟨.inl .a⟩
  unfold accepts Certificates.Separable Rationalized
  apply exists_congr
  intro x
  have eq (t : Day v c) : reals (supplies G H) t =
      supplyAll H (Reduction.mono G) scale (ceiling v c) t (L := L) := funext (supplies_cast G t)
  simp only [Clears,Budget,index_iff,table_cast,eq,incomes_cast,weights_cast,and_assoc]


theorem signed_iff (H L : Type) [Fintype H] [Fintype L] (eu strict : Bool) :
    accepts G H L eu strict ↔ Selection.ThreeSAT G := by
  have ha : 0 < priceWeight L eu := by
    unfold priceWeight
    split
    · exact div_pos zero_lt_one (lt_of_lt_of_le zero_lt_one (card_ge L))
    · exact zero_lt_one
  rw [accepts_iff,← Reduction.monotone_iff]
  constructor
  · exact More.recover ha scale_pos (ceiling_pos v c)
  · rintro ⟨z,hz⟩
    exact More.accept ha scale_pos (ceiling_pos v c) separated upper hz

def fixedPrice (t : Day v c) (i : Pos ⊕ L) := markup t i / full L t

def fixedStock (H : Type) [Fintype H] (t : Day v c) (i : Pos ⊕ L) :=
  (value t i + Fintype.card H * tiny H L) / markup t i

theorem price_shift (t : Day v c) (i : Pos ⊕ L) :
    prices G t i = fixedPrice t i * 2^exponent G t i := by
  unfold prices untaxed fixedPrice
  ring

theorem stock_shift (H : Type) [Fintype H] (t : Day v c) (i : Pos ⊕ L) :
    supplies G H t i = fixedStock H t i / 2^exponent G t i := by
  unfold supplies original untaxed fixedStock
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem local_data (H L : Type) [Fintype H] [Fintype L] (t : Day v c) (G' : Form v c)
    (h : ∀ i j, Encoded.query t = some (i,j) → G i j = G' i j) :
    (prices (L:=L) G t = prices G' t) ∧ (supplies (L:=L) G H t = supplies G' H t) := by
  have he (i : Pos ⊕ L) : exponent G t i = exponent G' t i := by
    cases i <;> simp only [exponent,Encoded.local_sector t G G' h]
  constructor <;> funext i
  · rw [price_shift,price_shift,he]
  · rw [stock_shift,stock_shift,he]

def design (k n : ℕ) : Family (Bool ⊕ Fin k) (Pos ⊕ Fin n) := fun v c =>
  { D := Key v c
    query := fun t => Encoded.query (fromCode (Uniform.order (explicit v c) t))
    T := fun _ => Day v c
    nt := fun _ => ⟨.occ (.inr none) .a⟩
    idx := fun _ => (Uniform.order (explicit v c)).trans (node v c)
    p := fun G => prices G
    w := fun G => supplies G (Fin k)
    m := fun _ => incomes (Fin n)
    hp := fun G => price_pos_q G }

theorem faithful (k n : ℕ) (eu strict : Bool) :
    Faithful (design k n) (.separable eu strict) :=
  fun _ _ G => (signed_iff G (Fin k) (Fin n) eu strict).symm

theorem locality (k n : ℕ) (eu strict : Bool) :
    LocalFamily (design k n) (.separable eu strict) := by
  intro v c t G G' h
  obtain ⟨hp,hw⟩ := local_data G (Fin k) (Fin n)
    (fromCode (Uniform.order (explicit v c) t)) G' h
  exact congrArg₂ (fun p w => rowWord true p w
    (fun h : Bool ⊕ Fin k => incomes (Fin n) h (fromCode (Uniform.order (explicit v c) t)))) hp hw

def cell (k n : ℕ) (r : Key v c) : Cell v c where
  address := Encoded.query (fromCode r)
  out l := rowWord true (prices (L:=Fin n) (fun _ _ => l) (fromCode r))
    (supplies (fun _ _ => l) (Fin k) (fromCode r))
    (fun h : Bool ⊕ Fin k => incomes (Fin n) h (fromCode r))

theorem cell_lookup (k n v c : ℕ) (eu strict : Bool) :
    ((design k n v c).lookup (.separable eu strict)).cells =
      (explicit v c).items.map (cell k n) := by
  rw [← Uniform.order_list,List.map_map]
  rfl

end
end Equilibrium.Complexity.UniformK

