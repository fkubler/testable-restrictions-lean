import Equilibrium.GeneralEntry
import Mathlib.Data.List.FinRange

/-!
# Arithmetic guess addresses in the row-major matrix builder

All indices are zero-based. Each sum contributes the size of its earlier
blocks. Each product indexes the left factor first, with the right factor
varying fastest. The two orientations of a compiled row share one bit.
-/
namespace Equilibrium.Complexity.MatrixOrder
open Certificates Fintype
variable {I J : Type} {h t s : ℕ}

local instance sumLawful [BEq I] [BEq J] [LawfulBEq I] [LawfulBEq J] :
    LawfulBEq (I ⊕ J) where
  eq_of_beq := by
    rintro (a|a) (b|b) h
    · exact congrArg Sum.inl (LawfulBEq.eq_of_beq (show (a == b) = true from h))
    · contradiction
    · contradiction
    · exact congrArg Sum.inr (LawfulBEq.eq_of_beq (show (a == b) = true from h))
  rfl := by
    rintro (a|a) <;> exact (show (a == a) = true by simp)

namespace Rank
open scoped Classical

/-- A comparison-based scan avoids any dependence on which implementation
of Boolean equality was selected for a composite index. -/
noncomputable def scan (x : I) : List I → ℕ
  | [] => 0
  | i::l => if i = x then 0 else scan x l + 1

theorem idx_scan [BEq I] [LawfulBEq I] (l : List I) (x : I) :
    l.idxOf x = scan x l := by
  induction l with
  | nil => rfl
  | cons i l hi => simp only [List.idxOf_cons,cond_eq_if,beq_iff_eq,scan,hi]

theorem scan_map (f : I → J) (hf : Function.Injective f) (l : List I) (x : I) :
    scan (f x) (l.map f) = scan x l := by
  rw [← idx_scan,← idx_scan]
  induction l with
  | nil => rfl
  | cons i l hi =>
    simp only [List.map_cons,List.idxOf_cons,cond_eq_if,beq_iff_eq,hf.eq_iff,hi]

theorem scan_left (l r : List I) {i : I} (hi : i ∈ l) :
    scan i (l ++ r) = scan i l := by
  rw [← idx_scan,← idx_scan,List.idxOf_append_of_mem hi]

theorem scan_right (l r : List I) {i : I} (hi : i ∉ l) :
    scan i (l ++ r) = l.length + scan i r := by
  rw [← idx_scan,← idx_scan,List.idxOf_append_of_not_mem hi]

theorem scan_product (l : List I) (r : List J) {i : I} {j : J} (hi : i ∈ l) (hj : j ∈ r) :
    scan (i,j) (l ×ˢ r) = scan i l * r.length + scan j r := by
  induction l with
  | nil => simp at hi
  | cons x l ih =>
    simp only [List.product_cons,scan]
    by_cases h : x = i
    · subst x
      rw [scan_left _ _ (List.mem_map.mpr ⟨j,hj,rfl⟩),
        scan_map (fun j => (i,j)) (by intro a b h; exact (Prod.mk.inj h).2),if_pos rfl,
        Nat.zero_mul,Nat.zero_add]
    · have hnot : (i,j) ∉ r.map (fun k => (x,k)) := by simp [h]
      rw [scan_right _ _ hnot,List.length_map,ih ((List.mem_cons.mp hi).resolve_left (Ne.symm h)),
        if_neg h,Nat.succ_mul]
      omega

variable [Fintype I] [Fintype J]

theorem prod (l : Listing I) (r : Listing J) (i : I) (j : J) :
    scan (i,j) (l.prod r).items = scan i l.items * card J + scan j r.items := by
  rw [← r.count]
  exact scan_product _ _ (l.covers _) (r.covers _)

theorem left (l : Listing I) (r : Listing J) (i : I) :
    scan (.inl i) (l.sum r).items = scan i l.items := by
  simp only [Listing.sum]
  rw [scan_left _ _ (List.mem_map.mpr ⟨i,l.covers _,rfl⟩)]
  exact scan_map _ Sum.inl_injective _ _

theorem right (l : Listing I) (r : Listing J) (j : J) :
    scan (.inr j) (l.sum r).items = card I + scan j r.items := by
  simp only [Listing.sum]
  rw [scan_right _ _ (by simp),List.length_map,l.count]
  exact congrArg (card I + ·) (scan_map _ Sum.inr_injective _ _)

theorem fin {n : ℕ} (i : Fin n) : scan i (finList n).items = i.val := by
  rw [← idx_scan]
  exact List.idxOf_finRange i

theorem bit (b : Bool) : scan b Listing.bool.items = if b then 1 else 0 := by
  cases b <;> simp [scan,Listing.bool]

omit [Fintype I] in
theorem select_scan [DecidableEq I] (l : List I) (z : Word) (i : I) :
    select l z i = z[scan i l]?.getD false := by
  rw [select,idx_scan]
end Rank

def baseIndex : BaseRows (Fin h) (Fin t) (Fin s) → ℕ
  | .inl (a,u,i) => (a.val*t + u.val)*s + i.val
  | .inr (.inl (u,i)) => h*t*s + u.val*s + i.val
  | .inr (.inr (a,u)) => h*t*s + t*s + a.val*t + u.val

def genIndex : GeneralRows (Fin h) (Fin t) (Fin s) → ℕ
  | .inl r => baseIndex r
  | .inr (a,u,v,k) =>
      h*t*s + t*s + h*t + ((a.val*t + u.val)*t + v.val)*2 + (if k then 1 else 0)

def sepIndex : SepRows (Fin h) (Fin t) (Fin s) → ℕ
  | .inl r => baseIndex r
  | .inr (.inl (a,u)) => h*t*s + t*s + h*t + a.val*t + u.val
  | .inr (.inr (a,u,i,v,j)) =>
      h*t*s + t*s + h*t + h*t + (((a.val*t + u.val)*s + i.val)*t + v.val)*s + j.val

open Rank in
private theorem base_scan (r : BaseRows (Fin h) (Fin t) (Fin s)) :
    scan r (baseList h t s).items = baseIndex r := by
  rcases r with ⟨a,u,i⟩|⟨u,i⟩|⟨a,u⟩ <;>
    simp only [baseIndex,baseList,left,right,prod,fin,card_prod,card_fin] <;> ring

theorem baseIndex_eq (r : BaseRows (Fin h) (Fin t) (Fin s)) :
    (baseList h t s).items.idxOf r = baseIndex r := by
  rw [Rank.idx_scan,base_scan]

open Rank in
private theorem gen_scan (r : GeneralRows (Fin h) (Fin t) (Fin s)) :
    scan r (genList h t s).items = genIndex r := by
  rcases r with r|⟨a,u,v,k⟩
  · rw [genList,left,base_scan,genIndex]
  · simp only [genList,right,prod,fin,bit,genIndex,BaseRows,card_prod,card_fin,card_sum,card_bool]
    ring

theorem genIndex_eq (r : GeneralRows (Fin h) (Fin t) (Fin s)) :
    (genList h t s).items.idxOf r = genIndex r := by
  rw [Rank.idx_scan,gen_scan]

open Rank in
private theorem sep_scan (r : SepRows (Fin h) (Fin t) (Fin s)) :
    scan r (sepList h t s).items = sepIndex r := by
  rcases r with r|⟨a,u⟩|⟨a,u,i,v,j⟩
  · rw [sepList,left,base_scan,sepIndex]
  · simp only [sepList,right,left,prod,fin,sepIndex,BaseRows,card_prod,card_fin,card_sum]
    ring
  · simp only [sepList,right,prod,fin,sepIndex,BaseRows,card_prod,card_fin,card_sum]
    ring

theorem sepIndex_eq (r : SepRows (Fin h) (Fin t) (Fin s)) :
    (sepList h t s).items.idxOf r = sepIndex r := by
  rw [Rank.idx_scan,sep_scan]

theorem select_gen (z : Word) (r : GeneralRows (Fin h) (Fin t) (Fin s)) :
    select (genList h t s).items z r = z[genIndex r]?.getD false := by
  rw [Rank.select_scan,gen_scan]

theorem select_sep (z : Word) (r : SepRows (Fin h) (Fin t) (Fin s)) :
    select (sepList h t s).items z r = z[sepIndex r]?.getD false := by
  rw [Rank.select_scan,sep_scan]

theorem genIndex_lt (r : GeneralRows (Fin h) (Fin t) (Fin s)) :
    genIndex r < generalBits h t s := by
  have b := List.idxOf_lt_length ((genList h t s).covers r)
  rw [genIndex_eq,Listing.count,(general_size _ _ _).1] at b
  simpa only [card_fin] using b

theorem sepIndex_lt (r : SepRows (Fin h) (Fin t) (Fin s)) :
    sepIndex r < sepBits h t s := by
  have b := List.idxOf_lt_length ((sepList h t s).covers r)
  rw [sepIndex_eq,Listing.count,(sep_size _ _ _).1] at b
  simpa only [card_fin] using b

def varIndex : Var (Fin h) (Fin t) (Fin s) → ℕ
  | .inl (a,u,i) => (a.val*t + u.val)*s + i.val
  | .inr (a,u) => h*t*s + a.val*t + u.val

open Rank in
private theorem var_scan (r : Var (Fin h) (Fin t) (Fin s)) :
    scan r (varList h t s).items = varIndex r := by
  rcases r with ⟨a,u,i⟩|⟨a,u⟩ <;>
    simp only [varIndex,varList,left,right,prod,fin,card_prod,card_fin] <;> ring

theorem varIndex_eq (j : Var (Fin h) (Fin t) (Fin s)) :
    (varList h t s).items.idxOf j = varIndex j := by
  rw [Rank.idx_scan,var_scan]

theorem varIndex_lt (j : Var (Fin h) (Fin t) (Fin s)) :
    varIndex j < varCount h t s := by
  have b := List.idxOf_lt_length ((varList h t s).covers j)
  rw [varIndex_eq,Listing.count,(general_size _ _ _).2] at b
  simpa only [card_fin] using b

end Equilibrium.Complexity.MatrixOrder

