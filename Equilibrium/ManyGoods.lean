import Equilibrium.Utility
import Equilibrium.Replication

/-! Theorem 3. Compose the combinatorial, expenditure, replication, and
utility results. The prices and supplies lie in the image of the rationals. -/
noncomputable section
namespace Equilibrium.Reductions.D.Replication

variable {V X C : Type}

def Economic (A : Rankings V) (n : ℕ) :=
  ∃ z : Plan V n, BudgetClear A.economy z ∧
    ∀ h, (vectorBudgets (fun t => prices n (A.economy.p t))
      (prices_positive A n)).Rational (z h)

theorem utility_iff [Fintype V] [Nonempty V] (A : Rankings V) (n : ℕ) :
    Economic A n ↔ ∃ x, Feasible A.economy x ∧ GARP A.economy x := by
  rw [← replicate_iff A.economy n]
  apply exists_congr
  intro z
  apply and_congr_right
  intro hz
  exact forall_congr' (fun h => unit_iff _ (z h) (prices_positive A n)
    (hz.1 h) (hz.2.2 h))

def RatValue (a : ℝ) : Prop := ∃ q : ℚ, a = ↑q

private theorem ratOne : RatValue 1 := ⟨1,by simp⟩
private theorem ratZero : RatValue 0 := ⟨0,by simp⟩
private theorem ratNat (n : ℕ) : RatValue (n : ℝ) := ⟨n,by simp⟩
private theorem ratPower (n : ℕ) : RatValue (1000 ^ n) := ⟨1000 ^ n,by push_cast; rfl⟩

namespace RatValue
variable {a b : ℝ}
theorem add (h : RatValue a) (k : RatValue b) : RatValue (a+b) := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := k
  exact ⟨u+v,by push_cast; rfl⟩

theorem sub (h : RatValue a) (k : RatValue b) : RatValue (a-b) := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := k
  exact ⟨u-v,by push_cast; rfl⟩

theorem mul (h : RatValue a) (k : RatValue b) : RatValue (a*b) := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := k
  exact ⟨u*v,by push_cast; rfl⟩

theorem div (h : RatValue a) (k : RatValue b) : RatValue (a/b) := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := k
  exact ⟨u/v,by push_cast; rfl⟩

theorem sq (h : RatValue a) : RatValue (a^2) := by
  rw [pow_two]
  exact h.mul h
end RatValue

theorem unit_rat (A : Rankings V) (t : V) (i : Fin 3) : RatValue (A.unit t i) := by
  have sm : RatValue (A.small t) :=
    (ratOne.add (ratOne.div ((ratNat _).add ratOne))).div ⟨100,by norm_num⟩
  have part (j : Fin 3) : RatValue (A.part t j) :=
    (sm.mul (ratPower _)).div (ratPower _)
  apply RatValue.div _ (ratPower _)
  unfold Rankings.coeff Rankings.residual
  split_ifs <;> first | exact sm | exact (ratOne.sub (part _)).sub (part _)

theorem data_rat (A : Rankings V) (n : ℕ) (t : V) (i : Goods n) :
    RatValue (prices n (A.economy.p t) i) ∧ RatValue (supply A.economy n t i) := by
  have z : RatValue (A.z t) := unit_rat A t 0
  have first (j : Fin 4) : RatValue (A.first t j) := by
    unfold Rankings.first Rankings.vec
    split_ifs <;> first | exact ratPower _ | exact ratZero
  have second (j : Fin 4) : RatValue (A.second t j) := by
    unfold Rankings.second Rankings.vec
    split_ifs
    · exact (ratOne.sub ((show RatValue 2 from ⟨2,by norm_num⟩).mul z)).div (ratOne.sub z.sq)
    · exact ratZero
    · exact ratZero
    · exact ratOne.div (ratOne.sub z.sq)
  have p (j : Fin 4) : RatValue (A.prices t j) := by
    unfold Rankings.prices Rankings.vec
    split_ifs <;> first | exact unit_rat _ _ _ | exact (ratOne.sub z).add z.sq
  cases i with
  | inl j => exact ⟨p j.castSucc, (first j.castSucc).add (second j.castSucc)⟩
  | inr _ => exact ⟨p 3, ((first 3).add (second 3)).div ((ratNat _).add ratOne)⟩

/-- The economic reduction, for two consumers with unit incomes, any fixed
L ≥ 4, and an arbitrary finite signed 3-SAT instance. -/
theorem signed_to_many_goods [Fintype X] [Fintype C] (G : C → Pos → X × Bool)
    (L : ℕ) (hL : 4 ≤ L) :
    let A := (rankingSystem G).ordinals
    let n := L-4
    Finite (Subtype (Active (pathSystem G))) ∧ Fintype.card (Goods n) = L ∧
    (∀ t i, 0 < prices n (A.economy.p t) i ∧ 0 < supply A.economy n t i ∧
      RatValue (prices n (A.economy.p t) i) ∧ RatValue (supply A.economy n t i)) ∧
    (Economic A n ↔ Selection.ThreeSAT G) := by
  intro A n
  obtain ⟨fin,eq⟩ := signed_to_four_goods G
  letI : Fintype (Subtype (Active (pathSystem G))) := Fintype.ofFinite _
  letI : Nonempty (Subtype (Active (pathSystem G))) := ⟨⟨Node.occ (.inr none) .a, trivial⟩⟩
  exact ⟨fin, (all_dimensions A L hL).1,fun t i =>
    ⟨prices_positive A n t i,supply_positive A n t i,data_rat A n t i⟩,
    (utility_iff A n).trans eq⟩

end Equilibrium.Reductions.D.Replication
