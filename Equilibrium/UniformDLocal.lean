import Equilibrium.UniformDOrder

/-!
One signed input lookup per date. In the first two rank coordinates
an auxiliary node reaches an occurrence exactly on even slots with
the specified variable. Neither coordinate of that occurrence uses
another input literal.
-/
namespace Equilibrium.Complexity.UniformD
noncomputable section
open Reductions Reduction Mono D D.Replication D.Node D.RankVerifier
open scoped Classical
variable {v c : ℕ} (G G' : Form v c)

private theorem read_cap {V I : Type} {F : I → Pos → V}
    {neg : I → Pos → Bool} {L : Layout F neg} (A : Lists L)
    (x : V) (m : ℕ) (g : Fin 3) (hg : g = 0 ∨ g = 1) :
    A.cap (aux x m) g =
      if h : ∃ u : I × Pos, x = F u.1 u.2 ∧ m = L.idx u.1 u.2 then
        A.rank (occ h.choose.1 h.choose.2) g else A.K := by
  rcases hg with rfl|rfl <;> rfl

theorem cap_aux (x : VarAt v c) (r : RowAt v c) (j : Pos) (b : Bool)
    (g : Fin 3) (hg : g = 0 ∨ g = 1) :
    (graphLists G).cap (aux x (slotNo (r,j,b))) g =
    if b then limit v c else if x = mono G r j then
      (graphLists G).rank (occ r j) g else limit v c := by
  rw [read_cap _ _ _ _ hg]
  split
  · rename_i h
    obtain ⟨hx,he⟩ := h.choose_spec
    have e := slot_inj v c
      (show slotNo (r,j,b) = slotNo (h.choose.1,h.choose.2,false) from he)
    obtain ⟨hr,hjb⟩ := Prod.mk.inj e
    obtain ⟨hj,hb⟩ := Prod.mk.inj hjb
    have ee : h.choose = (r,j) := Prod.ext hr.symm hj.symm
    rw [ee] at hx ⊢
    change x = mono G r j at hx
    simp only [hb,hx,Bool.false_eq_true,if_false,if_true]
  · rename_i h
    rw [K_eq]
    split
    · rfl
    · rename_i hfalse
      have hb : b = false := Bool.eq_false_iff.mpr hfalse
      subst b
      rw [if_neg]
      intro e
      exact h ⟨(r,j),e,rfl⟩

private theorem occ_rank (r : RowAt v c) (j : Pos) (g : Fin 3)
    (hg : g = 0 ∨ g = 1) :
    (graphLists G).rank (occ r j) g = (graphLists G').rank (occ r j) g := by
  rcases hg with rfl|rfl <;> cases j <;> rfl

private theorem cap_agree (x : VarAt v c) (r : RowAt v c) (j : Pos) (b : Bool)
    (g : Fin 3) (hg : g = 0 ∨ g = 1)
    (h : ∀ i j', query (.inr (.inl (x,r,j,b))) = some (i,j') → G i j' = G' i j') :
    (graphLists G).cap (aux x (slotNo (r,j,b))) g =
      (graphLists G').cap (aux x (slotNo (r,j,b))) g := by
  rw [cap_aux _ _ _ _ _ _ hg,cap_aux _ _ _ _ _ _ hg,occ_rank G G' r j g hg]
  cases b
  · rw [RankLocal.mono_local G G' r j h]
  · rfl

theorem local_rankings (t : Date v c)
    (h : ∀ i j, query t = some (i,j) → G i j = G' i j) :
    (rankings G).rank (atDate G t) = (rankings G').rank (atDate G' t) ∧
    (rankings G).cap (atDate G t) = (rankings G').cap (atDate G' t) ∧
    (rankings G).top (atDate G t) = (rankings G').top (atDate G' t) := by
  change (graphLists G).rank (raw t) = (graphLists G').rank (raw t) ∧
    (graphLists G).cap (raw t) = (graphLists G').cap (raw t) ∧ top (raw t) = top (raw t)
  rcases t with ⟨x,m,(_|_)⟩|⟨x,r,j,b⟩|⟨i,j⟩
  · exact ⟨rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl⟩
  · refine ⟨rfl,?_,rfl⟩
    funext g
    fin_cases g
    · exact cap_agree G G' x r j b 0 (.inl rfl) h
    · exact cap_agree G G' x r j b 1 (.inr rfl) h
    · rfl
  · have he := RankLocal.mono_local G G' i .a h
    cases j
    · refine ⟨rfl,?_,rfl⟩
      rw [raw,Lists.cap,Lists.cap,he]
      rfl
    · exact ⟨rfl,rfl,rfl⟩
    · refine ⟨?_,rfl,rfl⟩
      rw [raw,Lists.rank,Lists.rank,he]
      rfl

theorem local_data (n : ℕ) (t : Date v c)
    (h : ∀ i j, query t = some (i,j) → G i j = G' i j) :
    (synthesize G n).p (atDate G t) = (synthesize G' n).p (atDate G' t) ∧
    (synthesize G n).w (atDate G t) = (synthesize G' n).w (atDate G' t) := by
  obtain ⟨r,c,p⟩ := local_rankings G G' t h
  have u (i : Fin 3) : unitQ (rankings G) (atDate G t) i =
      unitQ (rankings G') (atDate G' t) i := by
    unfold unitQ leftoverQ partQ smallQ
    simp only [r,c,p]
  constructor
  · funext i
    change priceQ (rankings G) n (atDate G t) i = priceQ (rankings G') n (atDate G' t) i
    cases i <;> simp only [priceQ,u]
  · funext i
    change stockQ (rankings G) n (atDate G t) i = stockQ (rankings G') n (atDate G' t) i
    cases i <;> simp only [stockQ,u,r]

end
end Equilibrium.Complexity.UniformD
