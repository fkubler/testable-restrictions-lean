import Equilibrium.UniformDLoop

/-! Polynomial evaluation of all three rank and cap coordinates from
the loop counters, one variable index and a fixed literal sign. -/
namespace Equilibrium.Complexity.UniformD
noncomputable section
open Reductions Reduction Mono D D.Node MatrixOrder Fintype
variable {X : Type} {x : X → Word} {v c : X → ℕ}
    {a : ∀ i, VarAt (v i) (c i)} {r : ∀ i, RowAt (v i) (c i)} {m : X → ℕ}
    {t : ∀ i, Date (v i) (c i)} {l : ∀ i, Idx (v i)}

abbrev form {v : ℕ} (c : ℕ) (l : Idx v) (b : Bool) : Form v c := fun _ _ => (l,b)

theorem limitPT (hv : PN x v) (hc : PN x c) :
    PN x (fun i => limit (v i) (c i)) :=
  ((numPT x 3).mul (((varCount hv hc).mul (widthPT hv hc)).add
    ((numPT x 3).mul (rowCount hv hc)))).add (numPT x 3)

theorem variablePT (hv : PN x v) (hc : PN x c) (ha : Var x a) (hm : PN x m) :
    PN x (fun i => variableLabel (a i) (m i)) :=
  ((varPT hv ha).mul (widthPT hv hc)).add hm

theorem masterPT (hv : PN x v) (hc : PN x c) (ha : Var x a) (hm : PN x m) :
    PN x (fun i => masterLabel (a i) (m i)) :=
  (hm.mul (varCount hv hc)).add (varPT hv ha)

private theorem occRank01 (G : ∀ i, Form (v i) (c i))
    (hv : PN x v) (hc : PN x c) (hr : Cl x r) (j : Pos) (g : Fin 3)
    (hg : g = 0 ∨ g = 1) :
    PN x (fun i => (graphLists (G i)).rank (occ (r i) j) g) := by
  have K := limitPT hv hc
  have two := numPT x 2
  have O := (numPT x 3).mul (rowPT hv hc hr)
  rcases hg with rfl|rfl <;> cases j
  · exact (K.add O).add (numPT x 1)
  · exact (K.add O).add (numPT x 3)
  · exact (K.add O).add two
  · exact (K.mul two).sub O
  · exact (K.mul two).sub (O.add two)
  · exact (K.mul two).sub (O.add (numPT x 1))

private theorem chooseVar {d : ∀ i, VarAt (v i) (c i)} {f g : X → ℕ}
    (hv : PN x v) (ha : Var x a) (hd : Var x d) (hf : PN x f) (hg : PN x g) :
    PN x (fun i => if a i = d i then f i else g i) := by
  have h := ((varPT hv ha).eq (varPT hv hd)).choose hf hg
  apply PT.changeOut h
  intro i
  have e : (varNumber (a i)).val = (varNumber (d i)).val ↔ a i = d i :=
    ⟨fun h => varNumber.injective (Fin.ext h),fun h => by rw [h]⟩
  simp only [decide_eq_true_eq,e,apply_ite unary]

private theorem capAux01 (hv : PN x v) (hc : PN x c) (ha : Var x a) (hr : Cl x r)
    (j : Pos) (b : Bool) (hl : Index x l) (s : Bool) (g : Fin 3) (hg : g = 0 ∨ g = 1) :
    PN x (fun i => (graphLists (form (c i) (l i) s)).cap
      (aux (a i) (slotNo (r i,j,b))) g) := by
  simp only [cap_aux _ _ _ _ _ _ hg]
  cases b
  · exact chooseVar hv ha (hr.literal hl s j)
      (occRank01 _ hv hc hr j g hg) (limitPT hv hc)
  · exact limitPT hv hc

theorem Block.ranks (ht : Block x t) (hv : PN x v) (hc : PN x c) (hl : Index x l) (s : Bool)
    (g : Fin 3) :
    PN x (fun i => (rankings (form (c i) (l i) s)).rank
      (atDate (form (c i) (l i) s) (t i)) g) := by
  have K := limitPT hv hc
  have one := numPT x 1
  have two := numPT x 2
  have three := numPT x 3
  cases ht with
  | path a ha m hm b =>
    have B := three.mul (variablePT hv hc ha hm)
    cases b <;> fin_cases g
    · exact B.add three
    · exact K.sub (B.add two)
    · exact B.add three
    · exact B.add two
    · exact K.sub (B.add one)
    · exact B.add two
  | aux a ha r hr j b =>
    have p := slotPT hv hc hr j b
    have B := three.mul (variablePT hv hc ha p)
    have E := two.mul (masterPT hv hc ha p)
    fin_cases g
    · exact B.add one
    · exact K.sub B
    · exact ((two.mul K).add E).add one
  | occ r hr j =>
    have O := three.mul (rowPT hv hc hr)
    have E := two.mul (masterPT hv hc (hr.literal hl s .a) (addressPT hv hc hr .a))
    fin_cases g
    · exact occRank01 (fun i => form (c i) (l i) s) hv hc hr j 0 (.inl rfl)
    · exact occRank01 (fun i => form (c i) (l i) s) hv hc hr j 1 (.inr rfl)
    · cases j
      · exact (K.add O).add one
      · exact (K.add O).add three
      · exact ((two.mul K).add E).add two

theorem Block.caps (ht : Block x t) (hv : PN x v) (hc : PN x c) (hl : Index x l) (s : Bool)
    (g : Fin 3) :
    PN x (fun i => (rankings (form (c i) (l i) s)).cap
      (atDate (form (c i) (l i) s) (t i)) g) := by
  have K := limitPT hv hc
  have one := numPT x 1
  have two := numPT x 2
  have three := numPT x 3
  have four := numPT x 4
  cases ht with
  | path a ha m hm b =>
    have B := three.mul (variablePT hv hc ha hm)
    have E := two.mul (masterPT hv hc ha hm)
    have E' := two.mul (masterPT hv hc ha (PN.add hm one))
    cases b <;> fin_cases g
    · exact B.add three
    · exact K.sub B
    · exact ((two.mul K).add E).add one
    · exact B.add four
    · exact K.sub (B.add one)
    · exact ((two.mul K).add E').add one
  | aux a ha r hr j b =>
    have E := two.mul (masterPT hv hc ha (slotPT hv hc hr j b))
    fin_cases g
    · exact capAux01 hv hc ha hr j b hl s 0 (.inl rfl)
    · exact capAux01 hv hc ha hr j b hl s 1 (.inr rfl)
    · exact ((two.mul K).add E).add one
  | occ r hr j =>
    have O := three.mul (rowPT hv hc hr)
    have E := two.mul (masterPT hv hc (hr.literal hl s .a) (addressPT hv hc hr .a))
    cases j <;> fin_cases g
    · exact (K.add O).add three
    · exact (K.mul two).sub O
    · exact ((two.mul K).add E).add one
    · exact (K.add O).add three
    · exact (K.mul two).sub (O.add one)
    · exact (four.mul K).add two
    · exact (K.add O).add two
    · exact (K.mul two).sub O
    · exact (four.mul K).add two

theorem Block.tops (ht : Block x t) (l : ∀ i, Idx (v i)) (s : Bool) :
    ∃ g, ∀ i, (rankings (form (c i) (l i) s)).top
      (atDate (form (c i) (l i) s) (t i)) = g := by
  cases ht with
  | path _ _ _ _ b =>
    cases b
    · exact ⟨0,fun _ => rfl⟩
    · exact ⟨1,fun _ => rfl⟩
  | aux => exact ⟨2,fun _ => rfl⟩
  | occ _ _ j =>
    cases j
    · exact ⟨1,fun _ => rfl⟩
    · exact ⟨0,fun _ => rfl⟩
    · exact ⟨0,fun _ => rfl⟩

end
end Equilibrium.Complexity.UniformD
