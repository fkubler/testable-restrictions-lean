import Equilibrium.ThreePartition

/-!
# Appendix Q.1. The normalized economy for three-partition

For a partition into m + 2 equal groups there are m + 1 intermediate
weights, tested at consecutive odd and even dates. Dates and the common
denominator M are integral. The first-good supplies below are divided by M.
-/
namespace Equilibrium.ThreePartition
noncomputable section

variable {H : Type*} [Fintype H] (a : H → ℕ) (m B : ℕ)

def pairM := 2 * (m + 2)

def pairDate (d : Date (Fin (m+1))) : ℕ :=
  2 * d.1.val + 1 + (if d.2 then 1 else 0)

def pairWeight (k : Fin (m+1)) : ℕ := (m+1-k.val)*B

theorem pair_bounds (d : Date (Fin (m+1))) :
    0 < (pairDate m d : ℝ) ∧ (pairDate m d : ℝ) < pairM m := by
  have hd := d.1.isLt
  have : 0 < pairDate m d ∧ pairDate m d < pairM m := by
    unfold pairDate pairM
    split <;> omega
  exact_mod_cast this

theorem pair_order (i j : Date (Fin (m+1))) :
    (pairDate m i : ℝ) < pairDate m j ↔ before i j := by
  rw [Nat.cast_lt]
  rcases i with ⟨i,u⟩
  rcases j with ⟨j,v⟩
  cases u <;> cases v <;> simp [before,pairDate] <;> omega

variable (hs : ∑ h, a h = (m+2)*B) (hb : 0 < B)

include hs hb in
theorem weight_bounds (k : Fin (m+1)) :
    1 ≤ (pairWeight m B k : ℝ) ∧ (pairWeight m B k : ℝ) + 1 ≤ total a := by
  have hp : 0 < m+1-k.val := by omega
  have hu : m+1-k.val < m+2 := by omega
  have lo : 1 ≤ pairWeight m B k := Nat.mul_pos hp hb
  have hi : pairWeight m B k + 1 ≤ (m+2)*B := Nat.mul_lt_mul_of_pos_right hu hb
  rw [total,← Nat.cast_sum,hs]
  exact_mod_cast And.intro lo hi

def pairR (d : Date (Fin (m+1))) : ℝ :=
  ((pairM m : ℝ)-pairDate m d)/pairDate m d

def pairW (d : Date (Fin (m+1))) : ℝ :=
  let pin := if d.2 then evenW else oddW
  pin (pairM m) (total a) (pairWeight m B d.1) (pairDate m d) / pairM m

include hs hb in
private theorem odd_supply (k : Fin (m+1)) :
    (pairWeight m B k : ℝ) < pairW a m B (k,false) ∧
    pairW a m B (k,false) < (pairWeight m B k : ℝ) + 1 ∧
    pairW a m B (k,false) < total a + pairR m (k,false)*pairWeight m B k := by
  obtain ⟨ht,hm⟩ := pair_bounds m (k,false)
  obtain ⟨hc,hu⟩ := weight_bounds a m B hs hb k
  exact odd_pin ht hm (zero_lt_one.trans_le hc) hu

include hs hb in
private theorem even_supply (k : Fin (m+1)) :
    (pairWeight m B k : ℝ) < pairW a m B (k,true) ∧
    pairW a m B (k,true) < total a + pairR m (k,true)*pairWeight m B k ∧
    total a + pairR m (k,true)*((pairWeight m B k : ℝ)-1) < pairW a m B (k,true) := by
  obtain ⟨ht,hm⟩ := pair_bounds m (k,true)
  obtain ⟨hc,hu⟩ := weight_bounds a m B hs hb k
  exact even_pin ht hm hc (lt_of_lt_of_le (lt_add_one _) hu)

def construct (hs : ∑ h, a h = (m+2)*B) (hb : 0 < B) : Target a (Fin (m+1)) where
  C := pairWeight m B
  r := pairR m
  W := pairW a m B
  pos d := div_pos (sub_pos.mpr (pair_bounds m d).2) (pair_bounds m d).1
  interior := by
    rintro ⟨k,c⟩
    cases c
    · have h := odd_supply a m B hs hb k
      exact ⟨h.1,h.2.2⟩
    · have h := even_supply a m B hs hb k
      exact ⟨h.1,h.2.1⟩
  odd k := (odd_supply a m B hs hb k).2.1
  even k := (even_supply a m B hs hb k).2.2

theorem construct_weight (k : Fin (m+1)) :
    (construct a m B hs hb).C k = (m+1-k.val)*B := rfl

theorem construct_supply (d : Date (Fin (m+1))) :
    (construct a m B hs hb).W d =
      if d.2 then evenW (pairM m) (total a) (pairWeight m B d.1) (pairDate m d) / pairM m
      else oddW (pairM m) (total a) (pairWeight m B d.1) (pairDate m d) / pairM m := by
  rcases d with ⟨k,c⟩
  cases c <;> rfl

theorem pair_limits (d : Date (Fin (m+1))) :
    1 ≤ (pairDate m d : ℝ) ∧ 1 ≤ (pairM m : ℝ)-pairDate m d := by
  obtain ⟨ht,hm⟩ := pair_bounds m d
  have ht' : 1 ≤ pairDate m d := by exact_mod_cast ht
  have hm' : pairDate m d + 1 ≤ pairM m := by exact_mod_cast hm
  rw [le_sub_iff_add_le,add_comm]
  exact_mod_cast And.intro ht' hm'

theorem construct_price (d : Date (Fin (m+1))) :
    prices (construct a m B hs hb) d = (pairDate m d : ℝ)/((pairM m : ℝ)-pairDate m d) := by
  change 1 / (((pairM m : ℝ)-pairDate m d)/pairDate m d) = _
  rw [one_div, inv_div]

/-- At unnormalized prices (t,M-t) and quantities multiplied by M,
the integer income is M² times the item weight. -/
theorem construct_income (d : Date (Fin (m+1))) (h : H) :
    ((pairM m : ℝ)-pairDate m d) * (pairM m * income (construct a m B hs hb) h d) =
      (pairM m : ℝ)^2 * a h := by
  have ne := (sub_pos.mpr (pair_bounds m d).2).ne'
  rw [income,construct_price]
  field_simp
  ring

theorem construct_order (i j : Date (Fin (m+1))) :
    prices (construct a m B hs hb) i < prices (construct a m B hs hb) j ↔ before i j := by
  have hi := pair_bounds m i
  have hj := pair_bounds m j
  have hm := hi.1.trans hi.2
  rw [construct_price,construct_price,← pair_order,
    div_lt_div_iff₀ (sub_pos.mpr hi.2) (sub_pos.mpr hj.2)]
  constructor
  · intro h
    apply (mul_lt_mul_right hm).mp
    linarith
  · intro h
    linarith [mul_lt_mul_of_pos_right h hm]

theorem construct_market (ha : ∀ i, 0 < a i) :
    MarketPass (construct a m B hs hb) ↔ Nested (construct a m B hs hb) :=
  proposition6 _ ha (construct_order a m B hs hb)

end
end Equilibrium.ThreePartition

