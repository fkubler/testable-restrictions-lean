import Equilibrium.UniformNMarket
import Equilibrium.Cases

/-! Explicit table for the hidden-income reduction. -/
namespace Equilibrium.Complexity.UniformN
noncomputable section
open Reductions Reduction
open Equilibrium.Reductions.N.Large (States People)
open Equilibrium.Reductions.N.Large.Q.HiddenLocal (query local_group)
open scoped Classical

variable {v c k : ℕ}

theorem local_data (G G' : Form v c) (n : ℕ) (t : Day v c k)
    (h : ∀ i j, query t = some (i,j) → G i j = G' i j) :
    (∀ i, price (mono G) k n t i = price (mono G') k n t i) ∧
    (∀ i, supply (mono G) k n t i = supply (mono G') k n t i) := by
  cases t with
  | inr _ => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | inl t =>
    have e := local_group G G' (k := k) t h
    constructor
    · intro i
      cases i <;> simp only [price,raw,e]
    · intro i
      cases i <;> simp only [supply,e]

def design (k n : ℕ) : Family (People k) (States n) := fun v c =>
  { D := Day v c k
    query := fun t => query (Uniform.order (explicit v c k) t)
    T := fun _ => Day v c k
    nt := fun _ => ⟨.inl (.anchor (none,false))⟩
    idx := fun _ => Uniform.order (explicit v c k)
    p := fun G => price (mono G) k n
    w := fun G => supply (mono G) k n
    m := fun _ _ _ => 0
    hp := fun G => price_pos (mono G) k n }

theorem faithful (k n : ℕ) : Faithful (design k n) .hidden :=
  fun _ _ G => signed G k n

theorem locality (k n : ℕ) : LocalFamily (design k n) .hidden := by
  intro v c t G G' h
  obtain ⟨p,w⟩ := local_data G G' n (Uniform.order (explicit v c k) t) h
  exact congrArg₂ (fun p w => rowWord (H := People k) false p w (fun _ => 0))
    (funext p) (funext w)

def cell (k n : ℕ) {v c : ℕ} (t : Day v c k) : Cell v c where
  address := query t
  out l := rowWord (H := People k) false
    (price (mono (fun _ _ => l)) k n t) (supply (mono (fun _ _ => l)) k n t) (fun _ => 0)

theorem cell_lookup (k n v c : ℕ) :
    ((design k n v c).lookup .hidden).cells = (explicit v c k).items.map (cell k n) := by
  rw [← Uniform.order_list,List.map_map]
  rfl

theorem key_lookup (k n v c : ℕ) :
    ((design k n v c).lookup .hidden).cells =
      (keys v c k).items.map (fun d => cell k n (decode d)) := by
  rw [cell_lookup,explicit]
  simp only [List.map_map]
  rfl

end
end Equilibrium.Complexity.UniformN
