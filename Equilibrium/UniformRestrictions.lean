import Equilibrium.KTable
import Equilibrium.NTable

/-! The additional input restrictions in Theorems 6 and 9. -/
namespace Equilibrium.Complexity
open Reductions Fintype
namespace UniformK
theorem unit (n v c : ℕ) (G : Form v c) : UnitMarket ((design 0 n v c).sample G) := by
  constructor
  · intro t i
    change 0 < supplies G (Fin 0) t i
    have s : 0 < (supplies G (Fin 0) t i : ℝ) := by
      rw [supplies_cast]
      exact K.More.supply_pos (Fin 0) scale_pos (ceiling_pos v c) _ _
    exact_mod_cast s
  · rintro (a|a) t
    · rfl
    · exact Fin.elim0 a

theorem restricted6 (n : ℕ) (eu strict : Bool) (satHard : Hard sat) (lp : PolynomialLP) :
    Complete (restricted (.separable eu strict)
      (UnitMarket (H := Bool ⊕ Fin 0) (S := Pos ⊕ Fin n))) :=
  on_subset (locality 0 n eu strict) (faithful 0 n eu strict) _ (unit n)
    satHard lp Reader.tableReader (prepare 0 n eu strict) (compiler _ _ _)

end UniformK

namespace UniformN
open N.Large (People States)
open Certificates (reals)
theorem inverse (k n v c : ℕ) (G : Form v c) : Hidden.Inverse ((design k n v c).sample G) := by
  have hn : (0 : ℝ) < card (States n) := by exact_mod_cast (card_pos (α := States n))
  let p := price (Reduction.mono G) k n
  let w := supply (Reduction.mono G) k n
  constructor
  · intro t i
    change 0 < reals w t i
    unfold w
    rw [cast_supply]
    exact (positive _ _ _ _ _).2
  · intro t i j e
    change (reals p t i < reals p t j ∧ reals w t j < reals w t i) ∨
      (reals p t j < reals p t i ∧ reals w t i < reals w t j)
    simp only [p,w,cast_supply,cast_price,div_lt_div_iff_of_pos_right hn]
    exact strict_order _ _ _ t i j e

theorem restricted9 (k n : ℕ) (satHard : Hard sat) (lp : PolynomialLP) :
    Complete (restricted .hidden (Hidden.Inverse (H := People k) (S := States n))) :=
  on_subset (locality k n) (faithful k n) _ (inverse k n) satHard lp Reader.tableReader
    (prepare k n) (compiler _ _ _)
end UniformN
end Equilibrium.Complexity
