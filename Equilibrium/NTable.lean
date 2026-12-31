import Equilibrium.NBlocks
import Equilibrium.UniformNDesign

/-!
# Theorem 9. A polynomial-time mapping on the binary encodings

The state prices and aggregate supplies are serialized as reduced
fractions. Both numbers of additional agents and states are fixed,
while the signed formula and its dimensions vary.
-/
namespace Equilibrium.Complexity.UniformN
noncomputable section
open MatrixOrder Reductions Reduction
open Equilibrium.Reductions.N.Large (States People)
open Equilibrium.Reductions.N.Large.Q (height)

variable {X : Type} {x : X → Word} {v c : X → ℕ} {k n : ℕ}
    {d : ∀ i, Day (v i) (c i) k} {l : ∀ i, Idx (v i)}

theorem OK.rawPT (h : OK x d) (hv : PN x v) (hc : PN x c) (hl : Index x l)
    (s : Bool) (p : States n) :
    RQ x (fun i => raw (mono (fun _ _ => (l i,s))) k n (d i) p) := by
  cases h with
  | main t ht =>
    cases p with
    | inl p =>
      exact (RQ.const x (if p = .a then 101/100 else 1)).mul
        (ht.scalePT hv hc hl s p) arithmetic
    | inr j => exact (blockPT hv hc).mul (RQ.const x (200^j.val)) arithmetic
  | extra j =>
    simp only [raw]
    exact RQ.const x _

theorem OK.pricePT (h : OK x d) (hv : PN x v) (hc : PN x c) (hl : Index x l)
    (s : Bool) (p : States n) :
    RQ x (fun i => price (mono (fun _ _ => (l i,s))) k n (d i) p) :=
  (h.rawPT hv hc hl s p).div (RQ.const x (Fintype.card (States n))) arithmetic

theorem OK.supplyPT (h : OK x d) (hv : PN x v) (hc : PN x c) (hl : Index x l)
    (s : Bool) (p : States n) :
    RQ x (fun i => supply (mono (fun _ _ => (l i,s))) k n (d i) p) := by
  cases h with
  | main t ht =>
    cases p with
    | inl p =>
      exact (RQ.const x (if p = .a then 13 else 4)).div
        (ht.scalePT hv hc hl s p) arithmetic
    | inr j =>
      exact (RQ.const x 4).div
        ((blockPT hv hc).mul (RQ.const x (200^j.val)) arithmetic) arithmetic
  | extra j =>
    simp only [supply]
    split_ifs
    · exact tinyPT hv hc k
    · exact RQ.const x (height k j.val)
    · exact RQ.const x (height k j.val + 1)
    · exact (tinyPT hv hc k).div (RQ.const x (6 + (Fintype.equivFin _ p).val)) arithmetic

/-- Only prices and supplies are emitted, since incomes are unobserved. -/
theorem OK.emit (h : OK x d) (hv : PN x v) (hc : PN x c) (hl : Index x l)
    (s : Bool) (n : ℕ) :
    PT x (fun i => (cell k n (d i)).out (l i,s)) := by
  simp only [cell,rowWord,Bool.false_eq_true,if_false,List.append_nil]
  apply Uniform.vectorPT
  intro j
  exact ((h.pricePT hv hc hl s j).write arithmetic).append
    ((h.supplyPT hv hc hl s j).write arithmetic)

theorem OK.cellPT (h : OK x d) (hv : PN x v) (hc : PN x c) (n : ℕ) :
    PT x (fun i => (cell k n (d i)).code) := by
  apply Complexity.cellPT (fun i => cell k n (d i)) hv h.address
  intro Y y u hu l hl b
  exact (h.down u hu).emit (pn_lift hv u hu) (pn_lift hc u hu) hl b n

/-- The order is anchors, pairs of occurrence and partner dates, then the
additional dates. The order depends only on the two unary dimensions. -/
theorem prepare (k n : ℕ) : Prepare (design k n) .hidden := by
  apply prepare_of_lookupPT
  intro X x v c hv hc
  apply Mono.encode
  · exact dayCount hv hc k
  simp only [key_lookup,chunks,List.map_map,Function.comp_def]
  change PT x (fun i => chunks (keys (v i) (c i) k).items
    (fun r => (cell k n (decode r)).code))
  simp only [keys,chunks_sum,chunks_prod,chunks_bool]
  refine PT.append (PT.append ?_ ?_) ?_
  · apply Mono.varLoop hv hc
    intro Y y u hu a ha
    exact (OK.main (k:=k) _ (.anchor a ha)).cellPT (pn_lift hv u hu) (pn_lift hc u hu) n
  · apply Mono.rowLoop hv hc
    intro Y y u hu r hr
    apply Uniform.fixedPT
    intro j
    have e := pn_lift hv u hu
    have f := pn_lift hc u hu
    exact ((OK.main (k:=k) _ (.occ r hr j)).cellPT e f n).append
      ((OK.main (k:=k) _ (.partner r hr j)).cellPT e f n)
  · apply Uniform.fixedPT
    intro j
    exact (OK.extra (v:=v) (c:=c) j).cellPT hv hc n

theorem reduce9 (k n : ℕ) :
    Reduces sat (market (People k) (States n) .hidden) :=
  karp _ _ (locality k n) (faithful k n) Reader.tableReader (prepare k n)

theorem theorem9 (k n : ℕ) (satHard : Hard sat) (lp : PolynomialLP) :
    Complete (market (People k) (States n) .hidden) :=
  complete_of satHard (reduce9 k n) (membership _ _ _ lp)

end
end Equilibrium.Complexity.UniformN

