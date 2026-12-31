import Equilibrium.UniformOrder
import Equilibrium.UniformPairResult
import Equilibrium.Strong

/-!
# An explicitly ordered family of restricted price-pair economies

The dates and literal codes are fixed by the dimensions alone. The
permutation used by the abstract design is eliminated from the list of
lookup cells, leaving a map over the explicit listing of the dates.
-/

namespace Equilibrium.Complexity.Uniform
noncomputable section
open ThreeAgents ThreeAgents.Verifier ThreeAgents.Verifier.Replication Fintype
open scoped Classical

def design (k n : ℕ) : Family (TwoGoods.Agents k) (Goods n) := fun v c =>
  { D := Date (Idx v) (Idx c)
    query := fun t => Verifier.query (order (explicit v c) t)
    T := fun _ => Date (Idx v) (Idx c)
    idx := fun _ => order (explicit v c)
    p := fun _ => prices n UniformPair.price
    w := fun G => supplies n (UniformPair.stock (fromSAT G) (Fin k))
    m := fun G => incomes n (UniformPair.money (fromSAT G) (Fin k))
    hp := fun _ => positive_prices n UniformPair.price_pos }

theorem faithful (k n : ℕ) : Faithful (design k n) .general :=
  fun _ _ G => UniformPair.signed_low G k n

theorem locality (k n : ℕ) : LocalFamily (design k n) .general := by
  intro v c t G G' h
  obtain ⟨hw,hm⟩ := UniformPair.low_eq k n (order (explicit v c) t) G G' h
  exact congrArg₂ (rowWord true (prices n UniformPair.price (order (explicit v c) t))) hw hm

private theorem widen {u v : ℕ} {q : ℚ} (h : Small u q) (e : u ≤ v) : Small v q := by
  obtain ⟨i,hi,hu,eq⟩ := h
  exact ⟨i,hi,hu.trans e,eq⟩

private theorem cap_le (X C : Type) [Fintype X] [Fintype C] (k : ℕ) :
    cap (card X) (card C) k ≤ cap (card (Date X C)) (card (Date X C)) k := by
  rw [(sizes X C (Fin k)).2.1]
  unfold cap
  gcongr <;> omega

theorem low_data (k n v c : ℕ) (G : Form v c) :
    Strong.Low k n ((design k n v c).sample G) := by
  constructor
  · intro t i h
    obtain ⟨a,b,e⟩ := UniformPair.replicated_data (fromSAT G) (Fin k) n t i h
    have le := Nat.mul_le_mul_left (n+1) (cap_le (Idx v) (Idx c) k)
    simp only [card_fin k] at a b e
    exact ⟨widen a le,widen b le,widen e le⟩
  · exact fun t => ⟨UniformPair.restricted_price n t none,fun _ => rfl⟩

def lowCell (k n : ℕ) {v c : ℕ} (t : Date (Idx v) (Idx c)) : Cell v c where
  address := Verifier.query t
  out l := rowWord true (prices n UniformPair.price t)
    (supplies n (UniformPair.stock (fromSAT (fun _ _ => l)) (Fin k)) t)
    (fun h => incomes n (UniformPair.money (fromSAT (fun _ _ => l)) (Fin k)) h t)

theorem lowCell_lookup (k n v c : ℕ) :
    ((design k n v c).lookup .general).cells = (explicit v c).items.map (lowCell k n) := by
  rw [← order_list,List.map_map]
  rfl

end
end Equilibrium.Complexity.Uniform
