import Equilibrium.UniformOrder
import Equilibrium.UniformHighResult
import Equilibrium.Strong

/-!
# The explicit three-agent design for separability and expected utility

Both the query and the sample row use the same time permutation. In
particular, the emitted lookup cells follow the explicit list of dates.
-/
namespace Equilibrium.Complexity.Uniform
noncomputable section
open ThreeAgents Fintype
open Verifier (query fromSAT price price_pos weights cap Small sizes)

def highDesign (k : ℕ) : Family (TwoGoods.Agents k) Bool := fun v c =>
  { D := Date (Idx v) (Idx c)
    query := fun t => query (order (explicit v c) t)
    T := fun _ => Date (Idx v) (Idx c)
    idx := fun _ => order (explicit v c)
    p := fun _ => price
    w := fun G => UniformHigh.stock (fromSAT G) (Fin k)
    m := fun G => UniformHigh.money (fromSAT G) (Fin k)
    hp := fun _ => price_pos }

theorem high_faithful (k : ℕ) (eu strict : Bool) :
    Faithful (highDesign k) (.separable eu strict) := by
  intro v c G
  have hw : (weights (X := Idx v) (C := Idx c) eu) = fun _ => weight Bool eu := by
    funext t i
    simp [weight,weights]
  have h := UniformHigh.sat_separable G k eu strict
  rw [hw] at h
  exact h

theorem high_locality_model (k : ℕ) (a : Model) : LocalFamily (highDesign k) a := by
  intro v c t G G' h
  obtain ⟨hw,hm⟩ := UniformHigh.high_eq k (order (explicit v c) t) G G' h
  exact congrArg₂ (rowWord a.observed (price (order (explicit v c) t))) hw hm

theorem high_locality (k : ℕ) (eu strict : Bool) :
    LocalFamily (highDesign k) (.separable eu strict) :=
  high_locality_model k _

private theorem high_widen {u v : ℕ} {q : ℚ} (h : Small u q) (e : u ≤ v) : Small v q := by
  obtain ⟨i,hi,hu,eq⟩ := h
  exact ⟨i,hi,hu.trans e,eq⟩

private theorem high_cap (X C : Type) [Fintype X] [Fintype C] (k : ℕ) :
    cap (card X) (card C) k ≤ cap (card (Date X C)) (card (Date X C)) k := by
  rw [(sizes X C (Fin k)).2.1]
  unfold cap
  gcongr <;> omega

theorem high_data (k v c : ℕ) (G : Form v c) :
    Strong.High k ((highDesign k v c).sample G) := by
  constructor
  · intro t i h
    obtain ⟨a,b,e⟩ := UniformHigh.data (fromSAT G) (Fin k) t i h
    have le := high_cap (Idx v) (Idx c) k
    simp only [card_fin k] at a b e
    unfold Strong.amount
    rw [Nat.zero_add,one_mul]
    exact ⟨high_widen a le,high_widen b le,high_widen e le⟩
  · intro t
    change (price t false = 2 ∨ price t false = 10) ∧ price t true = 1
    cases e : cl t <;> simp [price,e]

def highCell (k : ℕ) {v c : ℕ} (t : Date (Idx v) (Idx c)) : Cell v c where
  address := query t
  out l := rowWord true (price t)
    (UniformHigh.stock (fromSAT (fun _ _ => l)) (Fin k) t)
    (fun h => UniformHigh.money (fromSAT (fun _ _ => l)) (Fin k) h t)

theorem highCell_lookup (k v c : ℕ) (eu strict : Bool) :
    ((highDesign k v c).lookup (.separable eu strict)).cells =
      (explicit v c).items.map (highCell k) := by
  rw [← order_list (explicit v c),List.map_map]
  rfl

end
end Equilibrium.Complexity.Uniform

