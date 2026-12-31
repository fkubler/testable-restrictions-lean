import Equilibrium.Blocks

/-!
# Assembling the lookup table from the four blocks of dates

The two variable-length loops use the unary dimensions of the input.
Clause positions are enumerated by a fixed three-element listing. A cell
contains its address and both signs of the response for each variable.
-/
namespace Equilibrium.Complexity.Uniform
open MatrixOrder ThreeAgents Fintype
noncomputable section

abbrev Outputs := ∀ {v c : ℕ}, Day v c → Complexity.Lit v → Word

private def record (out : Outputs) {v c : ℕ} (d : Day v c) : Cell v c :=
  ⟨Verifier.query d, out d⟩

private theorem blocksPT {X : Type} (x : X → Word) (v c : X → ℕ)
    (hv : PN x v) (hc : PN x c) (out : Outputs)
    (emit : ∀ {Y : Type} (y : Y → Word) (u : Y → X), PT y (fun i => x (u i)) →
      ∀ t : (i : Y) → Day (v (u i)) (c (u i)), Block y t →
        PT y (fun i => (record out (t i)).code)) :
    PT x (fun i => chunks (explicit (v i) (c i)).items (fun d => (record out d).code)) := by
  simp only [explicit,chunks_sum,chunks_prod]
  refine PT.append (PT.append ?_ ?_) (PT.append ?_ ?_)
  · apply singleLoop (hv.add (numPT x 1))
    intro Y y u hu a ha
    exact emit _ _ hu _ (.variableDay a ha)
  · apply singleLoop (hc.add (numPT x 1))
    intro Y y u hu a ha
    apply fixedPT (finList 3).items
    intro j
    exact emit _ _ hu _ (.auxiliary a ha j)
  · apply singleLoop (hc.add (numPT x 1))
    intro Y y u hu a ha
    exact emit _ _ hu _ (.clause a ha)
  · apply singleLoop (hc.add (numPT x 1))
    intro Y y u hu a ha
    apply fixedPT (finList 3).items
    intro j
    exact emit _ _ hu _ (.link a ha j)

private theorem dayCount {X : Type} (x : X → Word) (v c : X → ℕ)
    (hv : PN x v) (hc : PN x c) : PN x (fun i => card (Day (v i) (c i))) := by
  have eq (i : X) : card (Day (v i) (c i)) = v i + 1 + 7 * (c i + 1) := by
    simpa only [Day,Idx,card_fin] using (Verifier.sizes (Idx (v i)) (Idx (c i)) Unit).2.1
  simp only [eq]
  exact (hv.add (numPT x 1)).add ((numPT x 7).mul (hc.add (numPT x 1)))

/-- It suffices to implement the response at a date of known block
and a literal of known sign. All loop counters and headers are uniform. -/
theorem blocksPrepare {H S : Type} [Fintype H] [Fintype S]
    (D : Family H S) (m : Model) (out : Outputs)
    (pre : ∀ v c, ((D v c).lookup m).pre = header (card H) (card S) (card (Day v c)))
    (cells : ∀ v c, ((D v c).lookup m).cells =
      (explicit v c).items.map (fun d => ⟨Verifier.query d, out d⟩))
    (body : ∀ {Y : Type} (y : Y → Word) (v c : Y → ℕ), PN y v →
      ∀ t : (i : Y) → Day (v i) (c i), Block y t →
        ∀ l : (i : Y) → Idx (v i), Index y l →
          ∀ b : Bool, PT y (fun i => out (t i) (l i,b))) :
    Prepare D m := by
  apply prepare_of_lookupPT
  intro X x v c hv hc
  have size := dayCount x v c hv hc
  have prefixPT : PT x (fun i => ((D (v i) (c i)).lookup m).pre) := by
    simp only [pre,header]
    exact (PT.const x (unary (card H) ++ unary (card S))).append size
  have countPT : PN x (fun i => ((D (v i) (c i)).lookup m).cells.length) := by
    simp only [cells,List.length_map,Listing.count]
    exact size
  have all := blocksPT x v c hv hc out (by
    intro Y y u hu t ht
    refine cellPT (fun i => record out (t i)) (pn_lift hv u hu) ht.addr ?_
    intro Z z p hp l hl b
    exact body z _ _ (pn_lift (pn_lift hv u hu) p hp) _ (ht.down p hp) l hl b)
  refine PT.append (prefixPT.delimit.append countPT) ?_
  simp only [cells,List.map_map]
  exact all

end
end Equilibrium.Complexity.Uniform
