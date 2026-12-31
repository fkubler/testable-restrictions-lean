import Equilibrium.UniformDGrid

/-!
The variable paths have one auxiliary vertex for each slot, but only
one p and q vertex for each pair of consecutive slots. Their common
index therefore runs through a prefix of length width - 1. Occurrences
are listed separately, one for each of the three positions in each row.
-/

namespace Equilibrium.Complexity.UniformD
noncomputable section
open Reductions Reduction Mono D D.Replication D.Node Fintype MatrixOrder
variable {v c : ℕ}

abbrev Path (v c : ℕ) := Fin (width v c - 1)
abbrev Date (v c : ℕ) :=
  (VarAt v c × Path v c × Bool) ⊕ (VarAt v c × Slot v c) ⊕ (RowAt v c × Pos)

def positions : Listing Pos where
  items := [.a,.b,.c]
  covers i := by cases i <;> simp
  count := pos_card.symm

def slots (v c : ℕ) : Listing (Slot v c) :=
  (rows v c).prod (positions.prod Listing.bool)

def explicit (v c : ℕ) : Listing (Date v c) :=
  ((vars v c).prod ((finList (width v c - 1)).prod Listing.bool)).sum
    (((vars v c).prod (slots v c)).sum ((rows v c).prod positions))

/-- The arithmetic path index and the row-position-bit address describe
the same slots. The terminal slot has only an auxiliary vertex. -/
theorem path_slot (m : Path v c) : ∃! s : Slot v c, slotNo s = m.val := by
  have h : m.val < width v c := by have := m.isLt; omega
  let q := slotNumber (v:=v) (c:=c)
  obtain ⟨s,e⟩ := q.surjective ⟨m.val,h⟩
  have e' : slotNo s = m.val := congrArg Fin.val e
  exact ⟨s,e',fun t et => slot_inj v c (et.trans e'.symm)⟩

def raw : Date v c → Raw v c
  | .inl (x,m,false) => .p x m.val
  | .inl (x,m,true) => .q x m.val
  | .inr (.inl (x,s)) => .aux x (slotNo s)
  | .inr (.inr (r,j)) => .occ r j

def query : Date v c → Option (Idx c × Pos)
  | .inl _ => none
  | .inr (.inl (_,r,j,b)) => if b then none else RankLocal.source r j
  | .inr (.inr (r,_)) => RankLocal.source r .a

theorem raw_injective (v c : ℕ) : Function.Injective (raw (v:=v) (c:=c)) := by
  rintro (⟨x,m,(_|_)⟩|⟨x,s⟩|⟨r,j⟩) (⟨y,n,(_|_)⟩|⟨y,t⟩|⟨i,k⟩) e <;>
    simp only [raw] at e <;> try contradiction
  · obtain ⟨rfl,h⟩ := Node.p.inj e
    rw [Fin.ext h]
  · obtain ⟨rfl,h⟩ := Node.q.inj e
    rw [Fin.ext h]
  · obtain ⟨rfl,h⟩ := Node.aux.inj e
    rw [slot_inj v c h]
  · obtain ⟨rfl,rfl⟩ := Node.occ.inj e
    rfl

variable (G : Form v c)

theorem active (t : Date v c) : Active (graphLayout G) (raw t) := by
  rcases t with ⟨x,m,(_|_)⟩|⟨x,s⟩|⟨r,j⟩
  · change m.val+1 < width v c; have := m.isLt; omega
  · change m.val+1 < width v c; have := m.isLt; omega
  · exact slot_lt s
  · trivial

def atDate (t : Date v c) : Actual G := ⟨raw t,active G t⟩

theorem atDate_bijective : Function.Bijective (atDate G) := by
  refine ⟨fun _ _ h => raw_injective v c (congrArg Subtype.val h),?_⟩
  rintro ⟨t,h⟩
  cases t with
  | p x m =>
    change m+1 < width v c at h
    exact ⟨.inl (x,⟨m,by omega⟩,false),rfl⟩
  | q x m =>
    change m+1 < width v c at h
    exact ⟨.inl (x,⟨m,by omega⟩,true),rfl⟩
  | aux x m =>
    obtain ⟨s,e⟩ := (slotNumber (v:=v) (c:=c)).surjective ⟨m,h⟩
    exact ⟨.inr (.inl (x,s)),Subtype.ext (congrArg (Node.aux x) (congrArg Fin.val e))⟩
  | occ r j => exact ⟨.inr (.inr (r,j)),rfl⟩

def relabel : Date v c ≃ Actual G := Equiv.ofBijective (atDate G) (atDate_bijective G)

theorem datePT {X : Type} {x : X → Word} {v c : X → ℕ} (hv : PN x v) (hc : PN x c) :
    PN x (fun i => card (Date (v i) (c i))) := by
  have var := varCount hv hc
  have row := rowCount hv hc
  have ph := (widthPT hv hc).sub (numPT x 1)
  have hs := row.mul ((numPT x 3).mul (numPT x 2))
  simp only [Date,Path,Slot,card_prod,card_sum,card_fin,card_bool,pos_card] at *
  exact (var.mul (ph.mul (numPT x 2))).add ((var.mul hs).add (row.mul (numPT x 3)))

end
end Equilibrium.Complexity.UniformD
