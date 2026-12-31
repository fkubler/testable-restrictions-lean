import Equilibrium.UniformPair
import Equilibrium.MatrixOrder
import Equilibrium.Design

/-! Explicit order of literals and dates for the three-agent reduction. -/
namespace Equilibrium.Complexity.Uniform
noncomputable section
open ThreeAgents MatrixOrder
open scoped Classical

def number {v c : ℕ} (l : ThreeAgents.Lit (Idx v) (Idx c)) : ℕ :=
  1 + 2 * (match l.1 with
    | .inl x => x.val
    | .inr (i,j) => v+1+i.val*3+j.val) + if l.2 then 1 else 0

private def pos {v c : ℕ} : ThreeAgents.Var (Idx v) (Idx c) → ℕ
  | .inl x => x.val
  | .inr (i,j) => v+1+i.val*3+j.val

private theorem pos_bound {v c : ℕ} (x : ThreeAgents.Var (Idx v) (Idx c)) :
    pos x < v+1+(c+1)*3 := by
  rcases x with x|⟨i,j⟩
  · have := x.isLt
    change x.val < _
    omega
  · have hi := i.isLt
    have hj := j.isLt
    change v+1+i.val*3+j.val < _
    omega

private theorem pos_inj (v c : ℕ) : Function.Injective (pos (v := v) (c := c)) := by
  rintro (x|⟨i,j⟩) (y|⟨r,s⟩) e
  · exact congrArg Sum.inl (Fin.ext e)
  · have := x.isLt
    change x.val = v+1+r.val*3+s.val at e
    omega
  · have := y.isLt
    change v+1+i.val*3+j.val = y.val at e
    omega
  · have hj := j.isLt
    have hs := s.isLt
    change v+1+i.val*3+j.val = v+1+r.val*3+s.val at e
    exact congrArg Sum.inr (Prod.ext (Fin.ext (by change i.val = r.val; omega)) (Fin.ext (by change j.val = s.val; omega)))

private theorem num_eq {v c : ℕ} (x : ThreeAgents.Var (Idx v) (Idx c)) (b : Bool) :
    number (x,b) = 1+2*pos x + if b then 1 else 0 := by
  rcases x with x|⟨i,j⟩ <;> rfl

instance numbering (v c : ℕ) : UniformPair.Numbering (Idx v) (Idx c) where
  num := number
  pos l := by unfold number; omega
  inj := by
    rintro ⟨x,b⟩ ⟨y,d⟩ e
    rw [num_eq,num_eq] at e
    cases b <;> cases d <;> simp only [Bool.false_eq_true,if_false,if_true] at e
    · exact Prod.ext (pos_inj v c (by change pos x = pos y; omega)) rfl
    · omega
    · omega
    · exact Prod.ext (pos_inj v c (by change pos x = pos y; omega)) rfl
  bound := by
    rintro ⟨x,b⟩
    rw [num_eq]
    have := pos_bound x
    simp only [ThreeAgents.Lit,ThreeAgents.Var,Idx,Person,Fintype.card_sum,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_bool]
    split <;> omega

def explicit (v c : ℕ) : Listing (Date (Idx v) (Idx c)) :=
  ((finList (v+1)).sum ((finList (c+1)).prod (finList 3))).sum
    ((finList (c+1)).sum ((finList (c+1)).prod (finList 3)))

def orig (D : Type) [Fintype D] : Listing D where
  items := dates D
  covers _ := by simp [dates]
  count := by simp [dates]

def order {D : Type} [Fintype D] (L : Listing D) : D ≃ D :=
  (orig D).index.trans L.index.symm

theorem order_list {D : Type} [Fintype D] (L : Listing D) :
    (dates D).map (order L) = L.items := by
  change (orig D).items.map (order L) = _
  rw [← Listing.ofFn_index]
  simpa only [order,Equiv.trans_apply,Equiv.apply_symm_apply,id_eq,List.map_id] using
    (L.ofFn_index id)

end
end Equilibrium.Complexity.Uniform
