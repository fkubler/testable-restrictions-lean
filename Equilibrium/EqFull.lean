import Equilibrium.EqBound
import Equilibrium.EqGroups
import Equilibrium.EqTarget
import Equilibrium.EqConstant

/-! Composition for Proposition 6, including the two unnormalized quantities. -/
namespace Equilibrium.ThreePartition
noncomputable section
open Finset
variable {H : Type} [Fintype H] (a : H → ℕ) (m B : ℕ)
variable (hs : ∑ h, a h = (m+2)*B) (hb : 0 < B)
variable (ha : ∀ h, B < 4*a h ∧ 2*a h < B)

def clock (m : ℕ) (i : Date (Fin (m+1))) : ℝ := pairDate m i

theorem positiveM (m : ℕ) : 0 < (pairM m : ℝ) := by
  unfold pairM
  positivity

include ha in
theorem equilibrium_iff_triples :
    ConstantEquilibrium (construct a m B hs hb) (pairM m) (clock m) (pair_bounds m) ↔
      Groups a m B := by
  let D := construct a m B hs hb
  have hh : ∀ i, D.r i = ((pairM m : ℝ)-clock m i)/clock m i := fun _ => rfl
  exact (constant_iff D (positiveM m) (pair_bounds m) hh).symm.trans
    (market_groups_iff D (construct_weight a m B hs hb) hs hb ha (construct_order a m B hs hb))

theorem supplies_bounded (i : Date (Fin (m+1))) (g : Bool) :
    BoundedInt ((pairM m : ℝ)^2*total a)
      (actualSupply (construct a m B hs hb) (pairM m) (clock m) i g) := by
  let D := construct a m B hs hb
  obtain ⟨hl,hh⟩ := D.interior i
  obtain ⟨ht,hd⟩ := pair_limits m i
  obtain ⟨hc,he⟩ := weight_bounds a m B hs hb i.1
  have hz : ∃ k : ℤ, (pairM m : ℝ)*D.W i =
      pairM m * total a + ((pairM m : ℝ)-pairDate m i)*k := by
    unfold D
    rw [construct_supply]
    exact rounded_eq _ _ (pairWeight m B i.1) _ i.2 (positiveM _)
  have hz' : ∃ x y s : ℤ, (pairM m : ℝ) = x ∧ (pairDate m i : ℝ) = y ∧ total a = s :=
    ⟨pairM m,pairDate m i,∑ h, a h,by simp,by simp,by simp [total]⟩
  have hh' : D.W i < total a + ((pairM m : ℝ)-pairDate m i)/pairDate m i*(D.C i.1 : ℝ) := hh
  have h := integer_supplies ht hd (lt_of_lt_of_le zero_lt_one hc)
    (by linarith : (pairWeight m B i.1 : ℝ) < total a) hl hh' hz hz'
  cases g
  · exact h.1
  · exact h.2

include ha in
theorem proposition6_full :
    let M : ℝ := pairM m
    let D := construct a m B hs hb
    let L := M^2*total a
    (ConstantEquilibrium D M (clock m) (pair_bounds m) ↔ Groups a m B) ∧
    (∀ i, actualPrice M (clock m) i false + actualPrice M (clock m) i true = M) ∧
    (∀ i g, BoundedInt L (actualPrice M (clock m) i g) ∧
      BoundedInt L (actualSupply D M (clock m) i g)) ∧
    (∀ h, BoundedInt L (fixedIncome a M h)) := by
  intro M D L
  have hm : 1 ≤ M := by unfold M pairM; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hw : total a = ((m+2)*B : ℕ) := by rw [total,← Nat.cast_sum,hs]
  have hw' : 1 ≤ total a := by
    rw [hw]
    exact_mod_cast (show 1 ≤ (m+2)*B from Nat.mul_pos (by omega) hb)
  have hL : M ≤ L := by
    unfold L
    exact (by nlinarith : M ≤ M^2).trans (le_mul_of_one_le_right (sq_nonneg _) hw')
  refine ⟨equilibrium_iff_triples a m B hs hb ha,?_,?_,?_⟩
  · intro i
    simp [actualPrice]
  · intro i g
    refine ⟨?_,supplies_bounded a m B hs hb i g⟩
    obtain ⟨ht,hu⟩ := pair_bounds m i
    cases g
    · exact ⟨ht,hu.le.trans hL,pairDate m i,by simp [actualPrice,clock]⟩
    · refine ⟨sub_pos.mpr hu,(sub_le_self M ht.le).trans hL,(pairM m : ℤ)-pairDate m i,?_⟩
      simp [actualPrice,clock,M]
  · intro h
    have pos : 0 < a h := by have := (ha h).1; omega
    have le : (a h : ℝ) ≤ total a :=
      single_le_sum (f := fun h => (a h : ℝ)) (fun _ _ => by positivity) (mem_univ h)
    have mp : 0 < M := positiveM _
    exact ⟨mul_pos (sq_pos_of_pos mp) (by exact_mod_cast pos),
      mul_le_mul_of_nonneg_left le (sq_nonneg _), (pairM m : ℤ)^2 * a h,
      by simp [fixedIncome,M]⟩

end
end Equilibrium.ThreePartition
