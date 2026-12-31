import Equilibrium.KBlocks
import Equilibrium.UniformKEconomy

/-! Uniformity of the Appendix K construction, including the normalization
by the row budget and the additional agents and goods. -/
namespace Equilibrium.Complexity.UniformK
noncomputable section
open Reductions K MatrixOrder
variable {X : Type} {x : X → Word} {v c : X → ℕ}
    {t : ∀ i, Day (v i) (c i)} {l : ∀ i, Idx (v i)}

theorem OK.expPT (h : OK x t) (hv : PN x v) (hc : PN x c) (hl : Index x l) (b : Bool)
    {n : ℕ} (j : Pos ⊕ Fin n) :
    PN x (fun i => exponent (fun _ _ => (l i,b)) (t i) j) := by
  cases j with
  | inl j =>
    have e : ∃ pos : Pos, ∀ i, place (t i) j = pos := by
      by_cases a : Nonempty X
      · obtain ⟨i⟩ := a
        exact ⟨_,fun u => h.placeEq u i j⟩
      · exact ⟨.a,fun i => (a ⟨i⟩).elim⟩
    obtain ⟨pos,ha⟩ := e
    simp only [exponent,ha]
    exact (numPT x 10).mul (h.sectorPT hl b pos)
  | inr _ =>
    exact (numPT x 10).mul ((numPT x 32).mul
      ((numPT x 4).mul ((hv.add hc).add (numPT x 3))))

theorem OK.basePT (h : OK x t) (hv : PN x v) (hc : PN x c) (hl : Index x l) (b : Bool)
    {n : ℕ} (j : Pos ⊕ Fin n) :
    RQ x (fun i => untaxed (fun _ _ => (l i,b)) (t i) j) := by
  have g : RQ x (fun i => markup (t i) j) := by
    apply OK.fixed
    intro i u
    cases j <;> simp only [markup,h.placeEq i u]
  have p := RQ.power (h.expPT hv hc hl b j) 2 arithmetic
  simpa only [untaxed,Nat.cast_ofNat] using g.mul p arithmetic

theorem emit (h : OK x t) (hv : PN x v) (hc : PN x c) (hl : Index x l) (b : Bool)
    (k n : ℕ) :
    PT x (fun i => rowWord true (prices (L:=Fin n) (fun _ _ => (l i,b)) (t i))
      (supplies (fun _ _ => (l i,b)) (Fin k) (t i))
      (fun a : Bool ⊕ Fin k => incomes (Fin n) a (t i))) := by
  have f : RQ x (fun i => full (Fin n) (t i)) := by
    apply OK.fixed
    intro i u
    simp only [full,h.rowEq i u]
  apply Uniform.rowPT
  · intro j
    exact ((h.basePT hv hc hl b j).div f arithmetic).write arithmetic
  · intro j
    have d : RQ x (fun i => value (t i) j) := by
      apply OK.fixed
      intro i u
      cases j <;> simp only [value,h.rowEq i u,h.placeEq i u]
    have p := h.basePT hv hc hl b j
    exact ((d.div p arithmetic).add ((RQ.const x (Fintype.card (Fin k))).mul
      ((RQ.const x (tiny (Fin k) (Fin n))).div p arithmetic) arithmetic) arithmetic).write arithmetic
  · intro a
    apply RQ.write _ arithmetic
    apply OK.fixed
    intro i u
    cases a <;> simp only [incomes,full,h.rowEq i u]

theorem cellPT' (hv : PN x v) (hc : PN x c) (k n : ℕ) {r : ∀ i, Key (v i) (c i)}
    (h : OK x (fun i => fromCode (r i))) : PT x (fun i => (cell k n (r i)).code) := by
  apply cellPT (fun i => cell k n (r i)) hv h.address
  intro Y y u hu l hl b
  exact emit (h.down u hu) (pn_lift hv u hu) (pn_lift hc u hu) hl b k n

theorem prepare (k n : ℕ) (eu strict : Bool) :
    Prepare (design k n) (.separable eu strict) := by
  apply prepare_of_lookupPT
  intro X x v c hv hc
  apply Mono.encode
  · change PN x (fun i => Fintype.card (Key (v i) (c i)))
    have sz (i : X) : Fintype.card (Key (v i) (c i)) = Fintype.card (Var (v i) (c i)) * Fintype.card (Pair ⊕ Bridge ⊕ Aux × Bool) + Fintype.card (Clause (v i) (c i)) * Fintype.card (Pos × Bool) := by
      simp only [Key,NodeCode,Var,Clause,Fintype.card_sum,Fintype.card_prod]
    simp only [sz]
    exact ((Mono.varCount hv hc).mul (numPT x _)).add ((Mono.rowCount hv hc).mul (numPT x _))
  simp only [cell_lookup,chunks,List.map_map,Function.comp_def]
  change PT x (fun i => chunks (explicit (v i) (c i)).items (fun r => (cell k n r).code))
  simp only [explicit,chunks_sum,chunks_prod]
  apply PT.append
  · apply Mono.varLoop hv hc
    intro Y y u hu a ha
    apply Uniform.fixedPT
    rintro (p|s|⟨p,_|_⟩)
    · exact cellPT' (pn_lift hv u hu) (pn_lift hc u hu) k n
        (r:=fun i => .inl (a i,.inl p)) (.anchor a ha p)
    · exact cellPT' (pn_lift hv u hu) (pn_lift hc u hu) k n
        (r:=fun i => .inl (a i,.inr (.inl s))) (.bridge a ha s)
    · exact cellPT' (pn_lift hv u hu) (pn_lift hc u hu) k n
        (r:=fun i => .inl (a i,.inr (.inr (p,false)))) (.aux a ha p)
    · exact cellPT' (pn_lift hv u hu) (pn_lift hc u hu) k n
        (r:=fun i => .inl (a i,.inr (.inr (p,true)))) (.mate a ha p)
  · apply Mono.rowLoop hv hc
    intro Y y u hu a ha
    apply Uniform.fixedPT
    rintro ⟨p,_|_⟩
    · exact cellPT' (pn_lift hv u hu) (pn_lift hc u hu) k n
        (r:=fun i => .inr (a i,p,false)) (.occ a ha p)
    · exact cellPT' (pn_lift hv u hu) (pn_lift hc u hu) k n
        (r:=fun i => .inr (a i,p,true)) (.partner a ha p)

theorem reduce6 (k n : ℕ) (eu strict : Bool) :
    Reduces sat (market (Bool ⊕ Fin k) (Pos ⊕ Fin n) (.separable eu strict)) :=
  karp _ _ (locality k n eu strict) (faithful k n eu strict) Reader.tableReader
    (prepare k n eu strict)

theorem theorem6 (k n : ℕ) (eu strict : Bool) (satHard : Hard sat) (lp : PolynomialLP) :
    Complete (market (Bool ⊕ Fin k) (Pos ⊕ Fin n) (.separable eu strict)) :=
  complete_of satHard (reduce6 k n eu strict) (membership _ _ _ lp)

end
end Equilibrium.Complexity.UniformK
