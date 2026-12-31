import Equilibrium

/-! Corollary 2 with strictly positive incomes, for `2 + k` consumers and
`3 + n` goods. `UniformK.theorem6` classifies the problem on all samples.
The constructed incomes are positive, so the same reduction works on the
samples in which every income is positive. For two goods and three or more
consumers see `Uniform.strong5`, where all data are positive integers. -/
namespace Equilibrium.Complexity
open Reductions

theorem corollary2_positive (k n : ℕ) (eu strict : Bool) (satHard : Hard sat)
    (lp : PolynomialLP) :
    Complete (restricted (.separable eu strict)
      (fun x : Sample (Bool ⊕ Fin k) (Pos ⊕ Fin n) => ∀ h t, 0 < x.m h t)) :=
  on_subset (UniformK.locality k n eu strict) (UniformK.faithful k n eu strict) _
    (fun _ _ _ h t => K.More.Encoded.incomes_pos h t)
    satHard lp Reader.tableReader (UniformK.prepare k n eu strict) (compiler _ _ _)

end Equilibrium.Complexity

#check Equilibrium.Complexity.corollary2_positive
#print axioms Equilibrium.Complexity.corollary2_positive
