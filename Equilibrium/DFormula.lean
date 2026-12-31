import Equilibrium.UniformCompiler

/-! Computing the observation in Appendix D from its three ranks and caps.
The selected top good is fixed within a block. All arithmetic, including
the final encoding of reduced rational numbers, runs on binary words. -/
namespace Equilibrium.Complexity.UniformD
open Reductions.D RankVerifier

theorem formulaPT {X : Type} {x : X → Word} {V : X → Type}
    (A : ∀ i, Rankings (V i)) (t : ∀ i, V i) (n : ℕ)
    (hr : ∀ g, PN x (fun i => (A i).rank (t i) g))
    (hc : ∀ g, PN x (fun i => (A i).cap (t i) g))
    (ht : ∃ g, ∀ i, (A i).top (t i) = g) :
    PT x (fun i => rowWord true (priceQ (A i) n (t i)) (stockQ (A i) n (t i))
      (fun _ : Bool => 1)) := by
  obtain ⟨g,ht⟩ := ht
  have one := RQ.const x 1
  have rank (j) : RQ x (fun i => (1000 : ℚ) ^ (A i).rank (t i) j) := by
    simpa only [Nat.cast_ofNat] using RQ.power (hr j) 1000 arithmetic
  have cap (j) : RQ x (fun i => (1000 : ℚ) ^ (A i).cap (t i) j) := by
    simpa only [Nat.cast_ofNat] using RQ.power (hc j) 1000 arithmetic
  have small : RQ x (fun i => smallQ (A i) (t i)) := by
    have r := RQ.ofNat (BN.ofUnary (hr 0))
    exact (one.add (one.div (r.add one arithmetic) arithmetic) arithmetic).div
      (RQ.const x 100) arithmetic
  have part (j) : RQ x (fun i => partQ (A i) (t i) j) :=
    (small.mul (rank j) arithmetic).div (cap j) arithmetic
  have left : RQ x (fun i => leftoverQ (A i) (t i)) := by
    simp only [leftoverQ,ht]
    by_cases h : g = 0
    · simp only [if_pos h]
      exact (one.sub (part 1) arithmetic).sub (part 2) arithmetic
    simp only [if_neg h]
    by_cases u : g = 1
    · simp only [if_pos u]
      exact (one.sub (part 0) arithmetic).sub (part 2) arithmetic
    simp only [if_neg u]
    exact (one.sub (part 0) arithmetic).sub (part 1) arithmetic
  have unit (j) : RQ x (fun i => unitQ (A i) (t i) j) := by
    simp only [unitQ,ht]
    by_cases h : j = g
    · simp only [if_pos h]
      exact left.div (cap j) arithmetic
    simp only [if_neg h]
    exact small.div (cap j) arithmetic
  have square := (unit 0).sq arithmetic
  have den := one.sub square arithmetic
  apply Uniform.rowPT (fun i => priceQ (A i) n (t i)) (fun i => stockQ (A i) n (t i))
    (fun _ _ => 1)
  · rintro (j|j)
    · exact (unit j).write arithmetic
    · exact ((one.sub (unit 0) arithmetic).add square arithmetic).write arithmetic
  · rintro (j|j)
    · have corr := (one.sub ((RQ.const x 2).mul (unit 0) arithmetic) arithmetic).div den arithmetic
      simp only [stockQ]
      by_cases h : j = 0
      · simp only [if_pos h]
        exact ((rank j).add corr arithmetic).write arithmetic
      simp only [if_neg h,add_zero]
      exact (rank j).write arithmetic
    · exact ((one.div den arithmetic).div (RQ.const x ((n : ℚ)+1)) arithmetic).write arithmetic
  · exact fun _ => PT.const _ _

end Equilibrium.Complexity.UniformD
