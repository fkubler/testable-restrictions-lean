import Equilibrium.RationalMore
import Equilibrium.SepCompiler
import Equilibrium.IntegralTables

/-! A single matrix compiler for all preference models. -/
namespace Equilibrium.Complexity
noncomputable section

private abbrev Triple := ℕ × ℚ × ℚ
private def tripleWord (t : Triple) := unary t.1 ++ field t.2.1 ++ field t.2.2

theorem Arithmetic.scaled (A : Arithmetic) : ScaledDifference := by
  have p : PT tripleWord (fun i => unary i.1 ++ (field i.2.1 ++ field i.2.2)) :=
    (PT.refl tripleWord).changeOut (fun _ => List.append_assoc _ _ _)
  have read (j : ℕ) (h : j < 2) :
      PT tripleWord (fun i => field ([i.2.1,i.2.2][j]'(by simpa using h))) := by
    obtain ⟨f,hf,r⟩ := ReadField.polynomial
    apply ((PT.const _ (unary j ++ [false])).append p.natTail).trans
    refine ⟨f,hf,fun i => ?_⟩
    simpa [ReadField.input,ReadField.encoded] using r [i.2.1,i.2.2] j false (by simpa using h)
  have u : RQ tripleWord (fun i => i.2.1) := RQ.read (read 0 (by decide))
  have v : RQ tripleWord (fun i => i.2.2) := RQ.read (read 1 (by decide))
  obtain ⟨f,hf,e⟩ := ((u.sub v A).mul (RQ.ofNat (BN.ofUnary p.natHead)) A).write A
  exact ⟨f,hf,fun n u v => e (n,u,v)⟩

theorem Arithmetic.compile (A : Arithmetic) (H S : Type) [Fintype H] [Fintype S] (m : Model) :
    Compiler H S m := by
  cases m with
  | general => exact general_compiler _ _
  | separable eu strict =>
    cases eu
    · exact additive_compiler _ _ _
    · exact eu_compiler _ _ _ A.scaled
  | hidden => exact hidden_compiler _ _ A.scaled

namespace Uniform
theorem additive5 (k : ℕ) (strict : Bool) (satHard : Hard sat) (lp : PolynomialLP) :
    Complete (restricted (.separable false strict) (Strong.High k)) :=
  on_subset (high_locality k false strict) (high_faithful k false strict) _ (high_data k)
    satHard lp Reader.tableReader (prepareHigh k false strict) (additive_compiler _ _ strict)
end Uniform
end
end Equilibrium.Complexity
