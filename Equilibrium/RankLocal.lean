import Equilibrium.RankVerifier

/-!
# One input lookup per output date in Appendix D

An occurrence uses the first position of a monotone clause. An auxiliary
date uses the unique clause-position address encoded in its path index.
The latter determines the first two rank coordinates without inspecting
any other occurrence. All addresses are independent of the signed literals.
-/

namespace Equilibrium.Reductions.D.RankLocal
noncomputable section
open Node Reduction RankSize RankVerifier Replication
open scoped Classical
variable {X C : Type}

abbrev Raw (X C : Type) := Node (Copy X C) (Row X C)
abbrev Formula (X C : Type) := C → Pos → X × Bool

/-- Entries added by the monotone-clause transformation are constant.
Three of the six positions on each original pair of rows are literals. -/
def source : Row X C → Pos → Option (C × Pos)
  | .inl (i,false), .a => some (i,.a)
  | .inl (i,false), .b => some (i,.b)
  | .inl (_,false), .c => none
  | .inl (_,true), .a => none
  | .inl (i,true), .b => some (i,.c)
  | .inl (_,true), .c => none
  | .inr _, _ => none

variable (G G' : Formula X C)

theorem mono_local (i : Row X C) (j : Pos)
    (h : ∀ k l, source i j = some (k,l) → G k l = G' k l) :
    mono G i j = mono G' i j := by
  rcases i with ⟨i,z⟩|x
  · cases z <;> cases j
    · simp [mono,literal,h i .a rfl]
    · simp [mono,literal,h i .b rfl]
    · rfl
    · rfl
    · simp [mono,literal,h i .c rfl]
    · rfl
  · cases j <;> rfl

variable [Fintype X] [Fintype C]

private def digit : Pos → ℕ
  | .a => 0
  | .b => 1
  | .c => 2

def address (i : Row X C) (j : Pos) :=
  2 * (3 * (Fintype.equivFin _ i).val + digit j)

theorem address_eq (i : Row X C) (j : Pos) :
    (graphLayout G).idx i j = address i j := by
  cases j <;> rfl

/-- Invert the index of a monotone occurrence. Odd indices never attach. -/
def decode (m : ℕ) : Option (Row X C × Pos) :=
  if h : m/6 < Fintype.card (Row X C) then
    if m%2 = 0 then
      some ((Fintype.equivFin _).symm ⟨m/6,h⟩,
        if m%6 = 0 then .a else if m%6 = 2 then .b else .c)
    else none
  else none

theorem decoded (i : Row X C) (j : Pos) :
    decode (address i j) = some (i,j) := by
  have b : digit j < 3 := by cases j <;> simp [digit]
  have div : address i j / 6 = (Fintype.equivFin _ i).val := by unfold address; omega
  have even : address i j % 2 = 0 := by unfold address; omega
  have rest : address i j % 6 = 2 * digit j := by unfold address; omega
  have h : address i j / 6 < Fintype.card (Row X C) :=
    div.trans_lt (Fintype.equivFin _ i).isLt
  have eq : (⟨address i j/6,h⟩ : Fin _) = Fintype.equivFin _ i := Fin.ext div
  rw [decode, dif_pos h, if_pos even,eq,Equiv.symm_apply_apply,rest]
  cases j <;> rfl

/-- The dependency address takes a raw label, independent of the input G. -/
def query : Raw X C → Option (C × Pos)
  | .aux _ m => (decode (X := X) (C := C) m).bind (fun v => source v.1 v.2)
  | .p _ _ | .q _ _ => none
  | .occ i _ => source i .a

theorem active_iff (t : Raw X C) :
    Active (graphLayout G) t ↔ Active (graphLayout G') t := by
  cases t <;> rfl

/-- Transport is the identity on the raw date label. -/
def relabel : Date G ≃ Date G' where
  toFun t := ⟨t.val,(active_iff G G' _).mp t.property⟩
  invFun t := ⟨t.val,(active_iff G G' _).mpr t.property⟩
  left_inv _ := rfl
  right_inv _ := rfl


private def Attached (x : Copy X C) (m : ℕ) (u : Row X C × Pos) :=
  x = mono G u.1 u.2 ∧ m = (graphLayout G).idx u.1 u.2

private theorem attachment (x : Copy X C) (m : ℕ)
    (h : ∀ i j, query (aux x m) = some (i,j) → G i j = G' i j) :
    Attached G x m = Attached G' x m := by
  funext u
  unfold Attached
  rw [address_eq,address_eq]
  by_cases hm : m = address u.1 u.2
  · have hh : mono G u.1 u.2 = mono G' u.1 u.2 := by
      apply mono_local
      intro i j e
      apply h
      rw [query,hm,decoded]
      exact e
    rw [hh]
  · simp [hm]

private def readAt {α : Type} (P : α → Prop) (f : α → ℕ) (k : ℕ) : ℕ :=
  if h : ∃ u, P u then f h.choose else k

private theorem read_cap {V I : Type} {F : I → Pos → V}
    {neg : I → Pos → Bool} {L : Layout F neg} (A : Lists L)
    (x : V) (m : ℕ) (g : Fin 3) (hg : g = 0 ∨ g = 1) :
    A.cap (aux x m) g = readAt
      (fun u : I × Pos => x = F u.1 u.2 ∧ m = L.idx u.1 u.2)
      (fun u => A.rank (occ u.1 u.2) g) A.K := by
  rcases hg with rfl|rfl <;> rfl

private theorem occurrence01 (i : Row X C) (j : Pos) (g : Fin 3)
    (hg : g = 0 ∨ g = 1) :
    (graphLists G).rank (occ i j) g = (graphLists G').rank (occ i j) g := by
  rcases hg with rfl|rfl <;> cases j <;> rfl

private theorem aux_agree (x : Copy X C) (m : ℕ) (g : Fin 3)
    (hg : g = 0 ∨ g = 1)
    (h : ∀ i j, query (aux x m) = some (i,j) → G i j = G' i j) :
    (graphLists G).cap (aux x m) g = (graphLists G').cap (aux x m) g := by
  rw [read_cap _ _ _ _ hg,read_cap (graphLists G') _ _ _ hg]
  have e : (fun u : Row X C × Pos => x = mono G u.1 u.2 ∧ m = (graphLayout G).idx u.1 u.2) =
      (fun u => x = mono G' u.1 u.2 ∧ m = (graphLayout G').idx u.1 u.2) :=
    attachment G G' x m h
  rw [e]
  unfold readAt
  split
  · exact occurrence01 G G' _ _ _ hg
  · rfl


theorem raw_rank (t : Raw X C)
    (h : ∀ i j, query t = some (i,j) → G i j = G' i j) :
    (graphLists G).rank t = (graphLists G').rank t ∧
    (graphLists G).cap t = (graphLists G').cap t := by
  cases t with
  | p _ _ | q _ _ => exact ⟨rfl,rfl⟩
  | occ i j =>
    have he := mono_local G G' i .a h
    cases j
    · refine ⟨rfl, ?_⟩
      rw [Lists.cap,Lists.cap,he]
      rfl
    · exact ⟨rfl,rfl⟩
    · refine ⟨?_,rfl⟩
      rw [Lists.rank,Lists.rank,he]
      rfl
  | aux x m =>
    refine ⟨rfl, ?_⟩
    funext g
    fin_cases g
    · exact aux_agree G G' x m 0 (.inl rfl) h
    · exact aux_agree G G' x m 1 (.inr rfl) h
    · rfl

private theorem choice_eq {α : Type} {P Q : α → Prop}
    (hp : ∃ x, P x) (hq : ∃ x, Q x) (e : P = Q) : hp.choose = hq.choose := by
  subst Q
  rfl

theorem local_rankings (t : Date G)
    (h : ∀ i j, query t.val = some (i,j) → G i j = G' i j) :
    (signedRankings G).rank t = (signedRankings G').rank (relabel G G' t) ∧
    (signedRankings G).cap t = (signedRankings G').cap (relabel G G' t) ∧
    (signedRankings G).top t = (signedRankings G').top (relabel G G' t) := by
  obtain ⟨r,c⟩ := raw_rank G G' t.val h
  refine ⟨r,c,?_⟩
  exact choice_eq ((graphLists G).last t.val t.property)
    ((graphLists G').last t.val (relabel G G' t).property) (by rw [r,c])


/-- Every economic observation, including all replicated goods, depends
on at most one signed literal. The address uses only the raw date and the
indexing types, and transport preserves the raw date. -/
theorem local_data (n : ℕ) (t : Date G)
    (h : ∀ i j, query t.val = some (i,j) → G i j = G' i j) :
    let t' := relabel G G' t
    (∀ i, (synthesize G n).p t i = (synthesize G' n).p t' i) ∧
    (∀ i, (synthesize G n).w t i = (synthesize G' n).w t' i) ∧
    (∀ a, (synthesize G n).m a t = (synthesize G' n).m a t') := by
  intro t'
  obtain ⟨r,c,p⟩ := local_rankings G G' t h
  have u (i : Fin 3) : unitQ (signedRankings G) t i = unitQ (signedRankings G') t' i := by
    unfold unitQ leftoverQ partQ smallQ
    simp only [r,c,p]
    rfl
  refine ⟨?_,?_,fun _ => rfl⟩
  · intro i
    change priceQ (signedRankings G) n t i = priceQ (signedRankings G') n t' i
    cases i <;> simp only [priceQ,u]
  · intro i
    change stockQ (signedRankings G) n t i = stockQ (signedRankings G') n t' i
    cases i <;> simp only [stockQ,u,r]
    rfl

end
end Equilibrium.Reductions.D.RankLocal
