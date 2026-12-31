import Equilibrium.MonoPT

/-! Dense integer addresses for the variables and clauses of the
monotone transformation. Their values follow the loop order. -/

namespace Equilibrium.Complexity.UniformD
noncomputable section
open Reductions Reduction Mono MatrixOrder Fintype
variable {v c : ℕ}

def atomNo : AtomAt v c → ℕ
  | none => 0
  | some (.inl a) => a.val+1
  | some (.inr i) => v+1+i.val+1

theorem atomNo_lt (u : AtomAt v c) : atomNo u < card (AtomAt v c) := by
  simp only [AtomAt,Atom,Idx,card_option,card_sum,card_fin]
  rcases u with _|i|j
  · simp [atomNo]
  · have := i.isLt; simp only [atomNo]; omega
  · have := j.isLt; simp only [atomNo]; omega

theorem atomNo_inj (v c : ℕ) : Function.Injective (atomNo (v:=v) (c:=c)) := by
  rintro (_|a|b) (_|d|e) h <;> simp only [atomNo] at h
  all_goals first | rfl | omega | skip
  all_goals simp only [Option.some.injEq,Sum.inl.injEq,Sum.inr.injEq,Fin.ext_iff]; omega

def varNumber : VarAt v c ≃ Fin (card (VarAt v c)) :=
  Equiv.ofBijective
    (fun z => ⟨atomNo z.1 * 2 + z.2.toNat,by
      have := atomNo_lt z.1
      change _ < card (AtomAt v c × Bool)
      rw [card_prod,card_bool]
      cases z.2 <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      rintro ⟨a,b⟩ ⟨u,d⟩ h
      have e : atomNo a * 2 + b.toNat = atomNo u * 2 + d.toNat := congrArg Fin.val h
      apply Prod.ext
      · apply atomNo_inj v c
        change atomNo a = atomNo u
        cases b <;> cases d <;> simp only [Bool.toNat_false,Bool.toNat_true] at e <;> omega
      · change b = d
        cases b <;> cases d <;> simp only [Bool.toNat_false,Bool.toNat_true] at e <;> first | rfl | omega,
       (card_fin _).symm⟩)

def rowNo : RowAt v c → ℕ
  | .inl (i,b) => i.val * 2 + b.toNat
  | .inr a => (c+1)*2 + atomNo a

theorem rowNo_lt (r : RowAt v c) : rowNo r < card (RowAt v c) := by
  change _ < card ((Idx c × Bool) ⊕ AtomAt v c)
  rw [card_sum,card_prod,card_bool,card_fin]
  rcases r with ⟨i,b⟩|u
  · have := i.isLt
    cases b <;> simp only [rowNo,Bool.toNat_false,Bool.toNat_true] <;> omega
  · exact Nat.add_lt_add_left (atomNo_lt u) _

theorem rowNo_inj (v c : ℕ) : Function.Injective (rowNo (v:=v) (c:=c)) := by
  rintro (⟨a,b⟩|u) (⟨d,e⟩|z) h <;> simp only [rowNo] at h
  · cases b <;> cases e <;> simp only [Bool.toNat_true,Bool.toNat_false] at h <;>
      simp only [Sum.inl.injEq,Prod.mk.injEq,Fin.ext_iff] <;> first | omega | exact ⟨by omega,trivial⟩
  · have := a.isLt
    cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] at h <;> omega
  · have := d.isLt
    cases e <;> simp only [Bool.toNat_true,Bool.toNat_false] at h <;> omega
  · exact congrArg Sum.inr (atomNo_inj v c (Nat.add_left_cancel h))

def rowNumber : RowAt v c ≃ Fin (card (RowAt v c)) :=
  Equiv.ofBijective (fun r => ⟨rowNo r,rowNo_lt r⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => rowNo_inj v c (congrArg Fin.val h),(card_fin _).symm⟩)

abbrev Slot (v c : ℕ) := RowAt v c × Pos × Bool

def width (v c : ℕ) := 2 * (3 * card (RowAt v c))

def address (r : RowAt v c) (j : Pos) := 2 * (3 * (rowNumber r).val + tag j)

def slotNo (s : Slot v c) := address s.1 s.2.1 + s.2.2.toNat

theorem tag_lt (j : Pos) : tag j < 3 := by cases j <;> decide

theorem slot_lt (s : Slot v c) : slotNo s < width v c := by
  rcases s with ⟨r,j,b⟩
  have := (rowNumber r).isLt
  have hj := tag_lt j
  cases b <;> simp only [slotNo,address,width,Bool.toNat_true,Bool.toNat_false] <;> omega

theorem slot_inj (v c : ℕ) : Function.Injective (slotNo (v:=v) (c:=c)) := by
  rintro ⟨r,j,b⟩ ⟨s,k,d⟩ e
  have hj := tag_lt j
  have hk := tag_lt k
  simp only [slotNo,address] at e
  have h : (rowNumber r).val = (rowNumber s).val ∧ tag j = tag k ∧ b = d := by
    cases b <;> cases d <;> simp only [Bool.toNat_true,Bool.toNat_false] at e <;>
      first | omega | exact ⟨by omega,by omega,rfl⟩
  have jj : j = k := by cases j <;> cases k <;> simp [tag] at h ⊢
  rw [rowNumber.injective (Fin.ext h.1),jj,h.2.2]

theorem pos_card : card Pos = 3 := by decide

def slotNumber : Slot v c ≃ Fin (width v c) :=
  Equiv.ofBijective (fun s => ⟨slotNo s,slot_lt s⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => slot_inj v c (congrArg Fin.val h),by
        unfold Slot
        rw [card_fin,width,card_prod,card_prod,pos_card,card_bool]
        ring⟩)

section Computing
variable {X : Type} {x : X → Word} {v c : X → ℕ}

theorem atomPT (hv : PN x v) {a : ∀ i, AtomAt (v i) (c i)} (h : At x a) :
    PN x (fun i => atomNo (a i)) := by
  cases h with
  | none => exact numPT x 0
  | left i hi => exact PN.add hi (numPT x 1)
  | right i hi => exact ((hv.add (numPT x 1)).add hi).add (numPT x 1)

theorem varPT (hv : PN x v) {a : ∀ i, VarAt (v i) (c i)} (h : Var x a) :
    PN x (fun i => (varNumber (a i)).val) := by
  cases h with
  | mk _ ha b => exact ((atomPT hv ha).mul (numPT x 2)).add (numPT x b.toNat)

theorem rowPT (hv : PN x v) (hc : PN x c) {r : ∀ i, RowAt (v i) (c i)} (h : Cl x r) :
    PN x (fun i => (rowNumber (r i)).val) := by
  cases h with
  | mk i hi b => exact (PN.mul hi (numPT x 2)).add (numPT x b.toNat)
  | extra a ha => exact ((hc.add (numPT x 1)).mul (numPT x 2)).add (atomPT hv ha)

theorem addressPT (hv : PN x v) (hc : PN x c) {r : ∀ i, RowAt (v i) (c i)}
    (h : Cl x r) (j : Pos) : PN x (fun i => address (r i) j) :=
  (numPT x 2).mul (((numPT x 3).mul (rowPT hv hc h)).add (numPT x (tag j)))

theorem slotPT (hv : PN x v) (hc : PN x c) {r : ∀ i, RowAt (v i) (c i)}
    (h : Cl x r) (j : Pos) (b : Bool) : PN x (fun i => slotNo (r i,j,b)) :=
  (addressPT hv hc h j).add (numPT x b.toNat)

theorem widthPT (hv : PN x v) (hc : PN x c) :
    PN x (fun i => width (v i) (c i)) :=
  (numPT x 2).mul ((numPT x 3).mul (rowCount hv hc))

end Computing
end
end Equilibrium.Complexity.UniformD
