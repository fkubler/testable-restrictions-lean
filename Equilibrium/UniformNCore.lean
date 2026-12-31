import Equilibrium.UniformOrder
import Equilibrium.HiddenLocal

/-!
# Theorem 9. Explicit labels for groups and dates

The variable and clause dimensions are v+1 and c+1. Both signs of each
atom sit next to each other in the copy list. Group exponents occupy
consecutive intervals ordered by the four tiers of Appendix N.
-/
namespace Equilibrium.Complexity.UniformN
noncomputable section
open Reductions Reduction N Fintype MatrixOrder
open scoped Classical

abbrev At (v c : ℕ) := Atom (Idx v) (Idx c)
abbrev Cp (v c : ℕ) := Copy (Idx v) (Idx c)
abbrev Rw (v c : ℕ) := Row (Idx v) (Idx c)
abbrev Gr (v c : ℕ) := Group (Cp v c) (Rw v c)
abbrev Day (v c k : ℕ) := Large.Q.HiddenLocal.SignedDate (Idx v) (Idx c) k

variable {v c : ℕ}

def atomNum : At v c → ℕ
  | none => 0
  | some (.inl x) => 1+x.val
  | some (.inr i) => 1+(v+1)+i.val

def copyNum (x : Cp v c) := atomNum x.1*2 + x.2.toNat

def rowNum : Rw v c → ℕ
  | .inl (i,b) => i.val*2 + b.toNat
  | .inr z => (c+1)*2 + atomNum z

def number : Gr v c → ℕ
  | .spare x => copyNum x
  | .g x => card (Cp v c) + copyNum x
  | .e x => 2 * card (Cp v c) + copyNum x
  | .u i j => 3 * card (Cp v c) + 3 * rowNum i + tag j

theorem atom_card (v c : ℕ) : card (At v c) = (v+1)+(c+1)+1 := by
  simp [At,Atom,Idx,card_sum]

theorem copy_card (v c : ℕ) : card (Cp v c) = ((v+1)+(c+1)+1)*2 := by
  simp [Cp,Copy,Atom,Idx,card_prod,card_sum]

theorem row_card (v c : ℕ) :
    card (Rw v c) = (c+1)*2 + ((v+1)+(c+1)+1) := by
  simp [Rw,Row,Atom,Idx,card_prod,card_sum]

def groupEquiv (X C : Type) : Group X C ≃ (X × Pos) ⊕ (C × Pos) where
  toFun
    | .g x => .inl (x,.a)
    | .e x => .inl (x,.b)
    | .spare x => .inl (x,.c)
    | .u i j => .inr (i,j)
  invFun
    | .inl (x,.a) => .g x
    | .inl (x,.b) => .e x
    | .inl (x,.c) => .spare x
    | .inr (i,j) => .u i j
  left_inv t := by cases t <;> rfl
  right_inv t := by rcases t with ⟨x,j⟩|⟨i,j⟩; cases j <;> rfl; rfl

theorem group_card (v c : ℕ) :
    card (Gr v c) = card (Cp v c)*3 + card (Rw v c)*3 := by
  rw [card_congr (groupEquiv (Cp v c) (Rw v c)),card_sum]
  simp only [card_prod,pos_card]

theorem atom_bound (x : At v c) : atomNum x < card (At v c) := by
  rw [atom_card]
  rcases x with _|x|i
  · rw [atomNum]; omega
  · have := x.isLt; rw [atomNum]; omega
  · have := i.isLt; rw [atomNum]; omega

theorem atom_inj : Function.Injective (atomNum (v:=v) (c:=c)) := by
  rintro (_|x|i) (_|y|j) e
  all_goals simp only [atomNum,Option.some.injEq,Sum.inl.injEq,Sum.inr.injEq,Fin.ext_iff] at e ⊢
  all_goals first | rfl | omega

theorem copy_bound (x : Cp v c) : copyNum x < card (Cp v c) := by
  have h := atom_bound x.1
  rw [copy_card,← atom_card]
  unfold copyNum
  cases x.2 <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

theorem copy_inj : Function.Injective (copyNum (v:=v) (c:=c)) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ e
  cases a <;> cases b <;> simp [copyNum] at e ⊢
  all_goals first | exact atom_inj (by omega) | omega

theorem row_bound (i : Rw v c) : rowNum i < card (Rw v c) := by
  rw [row_card,← atom_card]
  rcases i with ⟨i,b⟩|z
  · have := i.isLt
    cases b <;> simp only [rowNum,Bool.toNat_true,Bool.toNat_false] <;> omega
  · have := atom_bound z
    rw [rowNum]; omega

theorem row_inj : Function.Injective (rowNum (v:=v) (c:=c)) := by
  rintro (⟨i,b⟩|x) (⟨j,d⟩|y) e
  · have hi := i.isLt
    have hj := j.isLt
    cases b <;> cases d <;> simp [rowNum,Fin.ext_iff] at e ⊢ <;> omega
  · have := i.isLt
    cases b <;> simp only [rowNum,Bool.toNat_true,Bool.toNat_false] at e <;> omega
  · have := j.isLt
    cases d <;> simp only [rowNum,Bool.toNat_true,Bool.toNat_false] at e <;> omega
  · simp only [rowNum,Nat.add_left_cancel_iff] at e
    exact congrArg Sum.inr (atom_inj e)


private theorem tag_bound (j : Pos) : tag j < 3 := by cases j <;> decide
private theorem tag_inj : Function.Injective tag := by
  intro i j e
  cases i <;> cases j <;> first | rfl | contradiction

theorem number_bound (g : Gr v c) : number g < card (Gr v c) := by
  rw [group_card]
  cases g with
  | g x | e x | spare x => have := copy_bound x; rw [number]; omega
  | u i j => have := row_bound i; have := tag_bound j; rw [number]; omega

theorem earlier {g h : Gr v c} (lt : Large.tier g < Large.tier h) : number g < number h := by
  cases g <;> cases h <;> simp [Large.tier] at lt
  all_goals rw [number,number]
  all_goals first | (rename_i x y; have := copy_bound x; omega) |
    (rename_i x i j; have := copy_bound x; omega)

theorem number_inj : Function.Injective (number (v:=v) (c:=c)) := by
  intro g h e
  rcases lt_trichotomy (Large.tier g) (Large.tier h) with t|t|t
  · exact ((earlier t).ne e).elim
  · cases g <;> cases h <;> simp [Large.tier] at t
    all_goals simp only [number,Nat.add_left_cancel_iff] at e
    all_goals first | (have h := copy_inj e; rw [h]) | skip
    rename_i i j r s
    have a := tag_bound j
    have b := tag_bound s
    have hi : i = r := row_inj (by omega)
    have hj : j = s := tag_inj (by omega)
    rw [hi,hj]
  · exact ((earlier t).ne e.symm).elim

def atomList (v c : ℕ) : Listing (At v c) := ((finList (v+1)).sum (finList (c+1))).opt
def copyList (v c : ℕ) : Listing (Cp v c) := (atomList v c).prod Listing.bool
def rowList (v c : ℕ) : Listing (Rw v c) :=
  ((finList (c+1)).prod Listing.bool).sum (atomList v c)

abbrev Key (v c k : ℕ) := (Cp v c ⊕ ((Rw v c × Pos) × Bool)) ⊕ Fin k
def keys (v c k : ℕ) : Listing (Key v c k) :=
  ((copyList v c).sum (((rowList v c).prod (Uniform.orig Pos)).prod Listing.bool)).sum (finList k)

def decode {k : ℕ} : Key v c k ≃ Day v c k where
  toFun
    | .inl (.inl x) => .inl (.anchor x)
    | .inl (.inr ((i,j),false)) => .inl (.occ i j)
    | .inl (.inr ((i,j),true)) => .inl (.partner i j)
    | .inr j => .inr j
  invFun
    | .inl (.anchor x) => .inl (.inl x)
    | .inl (.occ i j) => .inl (.inr ((i,j),false))
    | .inl (.partner i j) => .inl (.inr ((i,j),true))
    | .inr j => .inr j
  left_inv t := by rcases t with (x|⟨⟨i,j⟩,_|_⟩)|l <;> rfl
  right_inv t := by rcases t with (x|⟨i,j⟩|⟨i,j⟩)|l <;> rfl

def explicit (v c k : ℕ) : Listing (Day v c k) where
  items := (keys v c k).items.map decode
  covers d := List.mem_map.mpr ⟨decode.symm d,(keys _ _ _).covers _,decode.apply_symm_apply d⟩
  count := by rw [List.length_map,Listing.count,card_congr (decode (v:=v) (c:=c) (k:=k))]

theorem day_card (v c k : ℕ) :
    card (Day v c k) = card (Cp v c) + card (Rw v c)*3*2 + k := by
  rw [← card_congr (decode (v:=v) (c:=c) (k:=k))]
  simp only [Key,card_sum,card_prod,card_bool,pos_card,card_fin]

end
end Equilibrium.Complexity.UniformN
