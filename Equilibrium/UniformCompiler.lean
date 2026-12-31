import Equilibrium.AllModels
import Equilibrium.BinaryDiv

/-! Discharge the arithmetic and matrix-writing obligations. -/
namespace Equilibrium.Complexity

theorem arithmetic : Arithmetic where
  add := BN.add
  sub := BN.sub
  mul := BN.mul
  le := BN.le
  gcd := BN.gcd
  div := BN.div

theorem scaledDifference : ScaledDifference := arithmetic.scaled

theorem compiler (H S : Type) [Fintype H] [Fintype S] (m : Model) : Compiler H S m :=
  arithmetic.compile H S m

theorem membership (H S : Type) [Fintype H] [Fintype S] [Nonempty S] (m : Model)
    (lp : PolynomialLP) : InNP (market H S m) :=
  inNP m lp (compiler _ _ _)

namespace Uniform
theorem theorem5 (k : ℕ) (eu strict : Bool) (satHard : Hard sat) (lp : PolynomialLP) :
    Complete (market (TwoGoods.Agents k) Bool (.separable eu strict)) :=
  complete_of satHard (reduce5 k eu strict) (membership _ _ _ lp)

theorem strong5 (k : ℕ) (eu strict : Bool) (satHard : Hard sat) (lp : PolynomialLP) :
    Complete (restricted (.separable eu strict) (Strong.High k)) :=
  on_subset (high_locality k eu strict) (high_faithful k eu strict) _ (high_data k)
    satHard lp Reader.tableReader (prepareHigh k eu strict) (compiler _ _ _)

end Uniform
end Equilibrium.Complexity
