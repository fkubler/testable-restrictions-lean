import Equilibrium.InputBits
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.OfFn

/-!
# An explicit row-major matrix builder

The three lists are in input order. Products use lexicographic order, sums
put the left list first, and a new homogeneous coordinate is prepended.
The guess for each row is read at its position in the unexpanded list.
The two orientations of that row are consecutive in the final output.

The conversion to the abstract matrix encoding uses finite equivalences
only in the correctness proof. The builder itself uses lists throughout.
-/

namespace Equilibrium.Complexity.MatrixOrder
noncomputable section
open Certificates Fintype
open scoped Classical

variable {I J R V H T S : Type}

/-- A finite input alphabet in the order in which the items occur. -/
structure Listing (I : Type) [Fintype I] where
  items : List I
  covers : ∀ i, i ∈ items
  count : items.length = card I

namespace Listing
variable [Fintype I] [Fintype J]

def bool : Listing Bool where
  items := [false,true]
  covers i := by cases i <;> simp
  count := by simp

def prod (l : Listing I) (r : Listing J) : Listing (I × J) where
  items := l.items ×ˢ r.items
  covers i := List.mem_product.mpr ⟨l.covers _,r.covers _⟩
  count := by rw [List.length_product,l.count,r.count,card_prod]

def sum (l : Listing I) (r : Listing J) : Listing (I ⊕ J) where
  items := l.items.map Sum.inl ++ r.items.map Sum.inr
  covers i := by
    cases i
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,l.covers _,rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,r.covers _,rfl⟩)
  count := by rw [List.length_append,List.length_map,List.length_map,l.count,r.count,card_sum]

def opt (l : Listing I) : Listing (Option I) where
  items := none :: l.items.map some
  covers i := by cases i <;> simp [l.covers]
  count := by rw [List.length_cons,List.length_map,l.count,card_option]

variable (l : Listing I)

/-- Position as an actual list index. -/
def position [DecidableEq I] (i : I) : Fin (card I) :=
  ⟨l.items.idxOf i, l.count ▸ List.idxOf_lt_length (l.covers i)⟩

def atFin (i : Fin (card I)) : I := l.items[i.val]'(l.count.symm ▸ i.isLt)

theorem at_position [DecidableEq I] (i : I) : l.atFin (l.position i) = i :=
  List.getElem_idxOf (List.idxOf_lt_length (l.covers i))

def index [DecidableEq I] : I ≃ Fin (card I) :=
  Equiv.ofBijective l.position ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨Function.LeftInverse.injective l.at_position,(card_fin _).symm⟩)

theorem index_symm [DecidableEq I] (j : Fin (card I)) : l.index.symm j = l.atFin j := by
  obtain ⟨i,rfl⟩ := l.index.surjective j
  rw [Equiv.symm_apply_apply]
  exact (l.at_position i).symm

theorem ofFn_index [DecidableEq I] {α : Type} (f : I → α) :
    (List.ofFn fun i => f (l.index.symm i)) = l.items.map f := by
  simp only [index_symm]
  rw [← List.ofFn_getElem_eq_map l.items f,List.ofFn_congr l.count]
  rfl

/-- Only the proof comparing two serializations needs the ambient order. -/
def reindex : I ≃ I := l.index.trans (equivFin I).symm

theorem vector_reindex (f : I → Word) :
    vector (fun i => f (l.reindex.symm i)) = (l.items.map f).flatten := by
  unfold vector
  simp only [reindex,Equiv.symm_trans_apply,Equiv.symm_symm,Equiv.apply_symm_apply]
  rw [ofFn_index]

end Listing

def chunks (L : List I) (f : I → Word) : Word := (L.map f).flatten

def emit (rows : List I) (cols : List J) (P : LP I J) : Word :=
  unary rows.length ++ unary cols.length ++
    chunks rows fun i => field (P.b i) ++ chunks cols (fun j => field (P.A i j))

variable [Fintype I] [Fintype J]

def permuted (rows : Listing I) (cols : Listing J) (P : LP I J) : Matrix where
  rows := I
  cols := J
  data := ⟨fun i j => P.A (rows.reindex.symm i) (cols.reindex.symm j),
           fun i => P.b (rows.reindex.symm i)⟩

theorem permuted_code (rows : Listing I) (cols : Listing J) (P : LP I J) :
    (permuted rows cols P).code = emit rows.items cols.items P := by
  change unary (card I) ++ unary (card J) ++ vector
    (fun i => field (P.b (rows.reindex.symm i)) ++
      vector (fun j => field (P.A (rows.reindex.symm i) (cols.reindex.symm j)))) = _
  simp only [emit,rows.count,cols.count,chunks]
  have hc (i : I) := cols.vector_reindex (fun j => field (P.A i j))
  simp_rw [hc]
  exact congrArg (_ ++ ·) (rows.vector_reindex (fun i =>
    field (P.b i) ++ (cols.items.map (fun j => field (P.A i j))).flatten))

theorem permuted_same (rows : Listing I) (cols : Listing J) (P : LP I J) :
    Same ⟨I,J,P⟩ (permuted rows cols P) := by
  refine ⟨rows.reindex,cols.reindex,fun i => ?_,fun i j => ?_⟩
  · exact congrArg P.b (rows.reindex.symm_apply_apply i).symm
  · change P.A i j = P.A (rows.reindex.symm (rows.reindex i)) (cols.reindex.symm (cols.reindex j))
    simp


/-! Each input to the writer consists of three dimensions and rectangular
tables indexed directly by positions. Hidden incomes are omitted. -/
variable {h s t : ℕ}

def finList (n : ℕ) : Listing (Fin n) where
  items := List.ofFn id
  covers i := List.mem_ofFn.mpr ⟨i,rfl⟩
  count := by simp

def varList (h t s : ℕ) : Listing (Var (Fin h) (Fin t) (Fin s)) :=
  ((finList h).prod ((finList t).prod (finList s))).sum ((finList h).prod (finList t))

def baseList (h t s : ℕ) : Listing (BaseRows (Fin h) (Fin t) (Fin s)) :=
  ((finList h).prod ((finList t).prod (finList s))).sum
    (((finList t).prod (finList s)).sum ((finList h).prod (finList t)))

def genList (h t s : ℕ) : Listing (GeneralRows (Fin h) (Fin t) (Fin s)) :=
  (baseList h t s).sum
    ((finList h).prod ((finList t).prod ((finList t).prod Listing.bool)))

def sepList (h t s : ℕ) : Listing (SepRows (Fin h) (Fin t) (Fin s)) :=
  (baseList h t s).sum (((finList h).prod (finList t)).sum
    ((finList h).prod ((finList t).prod ((finList s).prod ((finList t).prod (finList s))))))

structure Input (h t s : ℕ) where
  p : Fin t → Fin s → ℚ
  w : Fin t → Fin s → ℚ
  m : Fin h → Fin t → ℚ

def source (a : Model) (x : Input h t s) : Word :=
  header h s t ++ (List.ofFn fun u =>
    (List.ofFn fun i => field (x.p u i) ++ field (x.w u i)).flatten ++
      if a.observed then (List.ofFn fun k => field (x.m k u)).flatten else []).flatten

def data (x : Input h t s) (eu : Bool) : Fields.Data (Fin h) (Fin t) (Fin s) :=
  ⟨x.p,x.w,x.m,fun _ _ => if eu then 1/(s:ℚ) else 1⟩

def select [DecidableEq R] (rs : List R) (z : Word) (r : R) : Bool :=
  z[rs.idxOf r]?.getD false

def run [Fintype R] [DecidableEq R] (rs : Listing R)
    (x : Fields.Data (Fin h) (Fin t) (Fin s))
    (program : R → Bool → Fields.Rule (Fin h) (Fin t) (Fin s)) (z : Word) :=
  emit (rs.prod Listing.bool).opt.items (varList h t s).opt.items
    (Fields.matrix x program (select rs.items z))

/-! Executable instruction selection. The abstract field program uses
classical equality on arbitrary finite types. Here comparisons use the
supplied decidable equality, in particular ordinary equality on Fin. -/
namespace Direct
open Fields
variable [DecidableEq H] [DecidableEq T] [DecidableEq S]

def point (j : Var H T S) (a : Atom H T S) : FormCode H T S :=
  fun i => if i = some j then a else .zero

def spend (h : H) (t r : T) : FormCode H T S
  | some (.inl (a,u,i)) => if a = h then if u = r then .price t i else .zero else .zero
  | _ => .zero

def total (t : T) (i : S) : FormCode H T S
  | some (.inl (_,r,j)) => if r = t then if j = i then .one else .zero else .zero
  | _ => .zero

def base (observed : Bool) : BaseRows H T S → Rule H T S
  | .inl a => ⟨cst .zero,.weak,point (.inl a) .one⟩
  | .inr (.inl (t,i)) => ⟨total t i,.equal,cst (.supply t i)⟩
  | .inr (.inr (h,t)) => if observed then ⟨spend h t t,.equal,cst (.income h t)⟩
      else ⟨cst .zero,.equal,cst .zero⟩

def gen : GeneralRows H T S → Bool → Rule H T S
  | .inl r, _ => base true r
  | .inr (h,t,r,k), false => ⟨cst (.income h t), if k then .weak else .strict,spend h t r⟩
  | .inr (h,t,r,k), true =>
      ⟨point (.inr (h,r)) .one,if k then .strict else .weak,point (.inr (h,t)) .one⟩

def sep (observed eu strict : Bool) : SepRows H T S → Bool → Rule H T S
  | .inl r, _ => base observed r
  | .inr (.inl a), _ => ⟨cst .zero,.strict,point (.inr a) .one⟩
  | .inr (.inr (h,t,i,r,j)), false =>
      ⟨point (.inl (h,t,i)) .one,.weak,point (.inl (h,r,j)) .one⟩
  | .inr (.inr (h,t,i,r,j)), true =>
    if eu = true ∨ i = j then
      ⟨point (.inr (h,t)) (.ratio t i),if strict then .strict else .weak,
        point (.inr (h,r)) (.ratio r j)⟩
    else ⟨cst .zero,.equal,cst .zero⟩

theorem point_eq (j : Var H T S) (a : Atom H T S) : point j a = Fields.unit j a := by
  funext i
  unfold point Fields.unit
  split_ifs <;> rfl

omit [DecidableEq S] in
theorem spend_eq (h : H) (t r : T) :
    spend (S := S) h t r = Fields.spend h t r := by
  funext i
  rcases i with _|⟨a,u,i⟩|b
  · rfl
  · simp only [spend,Fields.spend]
    split_ifs <;> rfl
  · rfl

omit [DecidableEq H] in
theorem total_eq (t : T) (i : S) :
    total (H := H) t i = Fields.total t i := by
  funext z
  rcases z with _|⟨a,u,j⟩|b
  · rfl
  · simp only [total,Fields.total]
    split_ifs <;> rfl
  · rfl

theorem base_eq (o : Bool) (r : BaseRows H T S) : base o r = Fields.base o r := by
  rcases r with a|⟨t,i⟩|⟨h,t⟩ <;> simp only [base,Fields.base,point_eq,total_eq,spend_eq]

theorem gen_eq : (gen (H:=H) (T:=T) (S:=S)) = Fields.gen := by
  funext r b
  rcases r with r|⟨h,t,u,k⟩ <;> cases b <;> simp only [gen,Fields.gen,base_eq,point_eq,spend_eq]

theorem sep_eq (o eu strict : Bool) :
    (sep (H:=H) (T:=T) (S:=S) o eu strict) = Fields.sep o eu strict := by
  funext r b
  rcases r with r|a|⟨h,t,i,u,j⟩ <;> cases b <;> simp only [sep,Fields.sep,base_eq,point_eq]
  all_goals split_ifs <;> rfl
end Direct

/-- The arithmetic program is evaluated in row-major order. Neither the
input word nor the output word involves a choice of enumeration. -/
def build (a : Model) (x : Input h t s) (z : Word) : Word :=
  match a with
  | .general => run (genList h t s) (data x false) Direct.gen z
  | .separable eu strict => run (sepList h t s) (data x eu) (Direct.sep true eu strict) z
  | .hidden => run (sepList h t s) (data x true) (Direct.sep false true true) z

def Builder (a : Model) : Prop :=
  ∃ f, Poly f ∧ ∀ {h t s} (x : Input h t s) (z : Word),
    f (pair (source a x) z) = build a x z

/-! A renaming of a row preserves every field, including the homogeneous
coordinate and the sign of the reverse orientation of an equality. -/
variable {R' V' H' S' T' : Type}
def Agree (g : V ≃ V') (u : Row V) (v : Row V') : Prop :=
  u.mode = v.mode ∧ (∀ j, u.left.c j = v.left.c (j.map g)) ∧
                    ∀ j, u.right.c j = v.right.c (j.map g)

theorem agree_compile (A : Table R V) (B : Table R' V') (e : R ≃ R') (g : V ≃ V')
    (ha : ∀ r k, Agree g (A r k) (B (e r) k)) (b : R' → Bool) :
    let P := compile A (fun r => b (e r))
    let Q := compile B b
    let re := (e.prodCongr (Equiv.refl Bool)).optionCongr
    let ce := g.optionCongr
    (∀ i, P.b i = Q.b (re i)) ∧ ∀ i j, P.A i j = Q.A (re i) (ce j) := by
  intro P Q re ce
  constructor
  · rintro (_|⟨r,k⟩)
    · rfl
    · change (A r (b (e r))).rhs = (B (e r) (b (e r))).rhs
      rw [Row.rhs,Row.rhs,(ha _ _).1]
  · rintro (_|⟨r,k⟩) j
    · cases j <;> rfl
    · change (A r (b (e r))).diff k j = (B (e r) (b (e r))).diff k (j.map g)
      obtain ⟨hm,hl,hr⟩ := ha r (b (e r))
      simp only [Row.diff,Row.reverse,hm,hl,hr]

def result (A : Test) (z : Word → Word) : Prop :=
  ∃ i : A.R ≃ Fin (card A.R), ∀ b, ∃ M : Matrix,
    Same (A.result (unpack i b)) M ∧ z b = M.code

theorem from_table [Fintype R] [Fintype V] [Fintype R'] [Fintype V'] [DecidableEq R']
    (A : Table R V) (B : Table R' V') (e : R ≃ R') (g : V ≃ V')
    (ha : ∀ r k, Agree g (A r k) (B (e r) k)) (rs : Listing R') (vs : Listing V')
    (out : Word → Word)
    (ho : ∀ z, out z = emit (rs.prod Listing.bool).opt.items vs.opt.items
      (compile B (select rs.items z))) :
    result (formTest A) out := by
  let i := e.trans (rs.index.trans (finCongr (card_congr e).symm))
  refine ⟨i,fun z => ?_⟩
  let b := select rs.items z
  let P := compile B b
  let rows := (rs.prod Listing.bool).opt
  let cols := vs.opt
  refine ⟨permuted rows cols P,?_,(ho z).trans (permuted_code rows cols P).symm⟩
  let re := (e.prodCongr (Equiv.refl Bool)).optionCongr
  let ce := g.optionCongr
  obtain ⟨hb,hA⟩ := agree_compile A B e g ha b
  refine ⟨re.trans rows.reindex,ce.trans cols.reindex,fun j => ?_,fun j k => ?_⟩
  · change (compile A (fun r => b (e r))).b j =
      P.b (rows.reindex.symm (rows.reindex (re j)))
    rw [Equiv.symm_apply_apply]
    exact hb j
  · change (compile A (fun r => b (e r))).A j k =
      P.A (rows.reindex.symm (rows.reindex (re j))) (cols.reindex.symm (cols.reindex (ce k)))
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact hA j k


section Rename
variable (u : H ≃ H') (v : T ≃ T') (w : S ≃ S')

def varEq : Var H T S ≃ Var H' T' S' :=
  (u.prodCongr (v.prodCongr w)).sumCongr (u.prodCongr v)

def baseEq : BaseRows H T S ≃ BaseRows H' T' S' :=
  (u.prodCongr (v.prodCongr w)).sumCongr ((v.prodCongr w).sumCongr (u.prodCongr v))

def genEq : GeneralRows H T S ≃ GeneralRows H' T' S' :=
  (baseEq u v w).sumCongr (u.prodCongr (v.prodCongr (v.prodCongr (Equiv.refl Bool))))

def sepEq : SepRows H T S ≃ SepRows H' T' S' :=
  (baseEq u v w).sumCongr
    ((u.prodCongr v).sumCongr (u.prodCongr (v.prodCongr (w.prodCongr (v.prodCongr w)))))

variable (x : Fields.Data H T S) (y : Fields.Data H' T' S')

structure Matches : Prop where
  price : ∀ t i, y.p (v t) (w i) = x.p t i
  supply : ∀ t i, y.w (v t) (w i) = x.w t i
  income : ∀ h t, y.m (u h) (v t) = x.m h t
  weight : ∀ t i, y.π (v t) (w i) = x.π t i

theorem var_left (h : H) (t : T) (i : S) :
    varEq u v w (.inl (h,t,i)) = .inl (u h,v t,w i) := rfl
theorem var_right (h : H) (t : T) :
    varEq u v w (.inr (h,t)) = .inr (u h,v t) := rfl

theorem single_map (g : Var H T S ≃ Var H' T' S') (q : ℚ) (k : Var H T S) (j : Option (Var H T S)) :
    (single (g k) q).c (j.map g) = (single k q).c j := by
  cases j <;> simp [single]

theorem const_map (g : Var H T S ≃ Var H' T' S') (q : ℚ) (j : Option (Var H T S)) :
    (const q).c (j.map g) = (const q).c j := by
  cases j <;> rfl

theorem aggregate_map (t : T) (i : S) (j : Option (Var H T S)) :
    (aggregate (v t) (w i)).c (j.map (varEq u v w)) = (aggregate t i).c j := by
  rcases j with _|⟨a,r,k⟩|⟨a,r⟩ <;> simp [aggregate,var_left,var_right]

variable (matchData : Matches u v w x y)
include matchData

theorem bill_map (h : H) (t r : T) (j : Option (Var H T S)) :
    (bill y.p (u h) (v t) (v r)).c (j.map (varEq u v w)) = (bill x.p h t r).c j := by
  rcases j with _|⟨a,s,k⟩|⟨a,s⟩ <;> simp [bill,var_left,var_right,matchData.price]

theorem base_map (o : Bool) (r : BaseRows H T S) :
    Agree (varEq u v w) (baseTable x.p x.w (if o then some x.m else none) r)
      (baseTable y.p y.w (if o then some y.m else none) (baseEq u v w r)) := by
  rcases r with ⟨h,t,i⟩|⟨t,i⟩|⟨h,t⟩ <;> cases o <;>
    simp [baseEq,baseTable,Agree,matchData.supply,matchData.income,
      ← var_left,← var_right u v w,const_map,single_map,aggregate_map,bill_map u v w x y matchData]

theorem general_map (r : GeneralRows H T S) (k : Bool) :
    Agree (varEq u v w) (generalTable x.p x.w x.m r k)
      (generalTable y.p y.w y.m (genEq u v w r) k) := by
  rcases r with r|⟨h,t,s,b⟩
  · exact base_map u v w x y matchData true r
  · cases b <;> cases k <;>
      simp [genEq,generalTable,Agree,matchData.income,← var_right u v w,
        const_map,single_map,bill_map u v w x y matchData]

theorem separable_map (o eu strict : Bool) (r : SepRows H T S) (k : Bool) :
    Agree (varEq u v w)
      (sepTable x.p x.w (if o then some x.m else none) x.π eu strict r k)
      (sepTable y.p y.w (if o then some y.m else none) y.π eu strict (sepEq u v w r) k) := by
  rcases r with r|⟨h,t⟩|⟨h,t,i,s,j⟩
  · exact base_map u v w x y matchData o r
  · simp [sepEq,sepTable,Agree,← var_right u v w,const_map,single_map]
  · cases k <;> by_cases he : eu = true ∨ i = j <;>
      simp only [sepEq,Equiv.sumCongr_apply,Sum.map_inr,Equiv.prodCongr_apply,Prod.map_apply,
        sepTable,Equiv.apply_eq_iff_eq,he,if_true,if_false] <;>
      simp [Agree,matchData.price,matchData.weight,← var_left,← var_right u v w,single_map,const_map]

end Rename


variable [Fintype H] [Fintype S] (x : Sample H S)

def observation : Listing x.T := ⟨x.order,x.covers,x.count⟩

/-- This coordinate change merely exposes the positions already used in
the sample word, with the supplied observation order as its middle index. -/
def coordinates : Input (card H) (card x.T) (card S) where
  p t i := x.p ((observation x).index.symm t) ((equivFin S).symm i)
  w t i := x.w ((observation x).index.symm t) ((equivFin S).symm i)
  m k t := x.m ((equivFin H).symm k) ((observation x).index.symm t)

theorem coordinates_source (a : Model) :
    source a (coordinates x) = Sample.code a x := by
  change header _ _ _ ++
      (List.ofFn (fun t => x.row a ((observation x).index.symm t))).flatten = _
  rw [Listing.ofFn_index]
  rfl

def originalData (eu : Bool) : Fields.Data H x.T S :=
  ⟨x.p,x.w,x.m,fun _ => weight S eu⟩

theorem coordinates_match (eu : Bool) :
    Matches (equivFin H) (observation x).index (equivFin S)
      (originalData x eu) (data (coordinates x) eu) := by
  constructor <;> intros <;> simp [originalData,data,coordinates,weight]

set_option maxHeartbeats 600000 in
theorem build_result (a : Model) :
    result (test a x) (build a (coordinates x)) := by
  cases a with
  | general =>
    have h := general_map _ _ _ _ _ (coordinates_match x false)
    refine from_table _ _ _ _ h (genList _ _ _) (varList _ _ _) _ ?_
    intro z
    simp only [build,run,Direct.gen_eq,Fields.general_matrix]
  | separable eu strict =>
    have h := separable_map _ _ _ _ _ (coordinates_match x eu) true eu strict
    refine from_table _ _ _ _ h (sepList _ _ _) (varList _ _ _) _ ?_
    intro z
    simp only [build,run,Direct.sep_eq,Fields.separable_matrix]
  | hidden =>
    have h := separable_map _ _ _ _ _ (coordinates_match x true) false true true
    refine from_table _ _ _ _ h (sepList _ _ _) (varList _ _ _) _ ?_
    intro z
    simp only [build,run,Direct.sep_eq,Fields.separable_matrix]

/-- It suffices to realize the single displayed list-to-list map, with no
reference to matrix feasibility, index permutations, or abstract labels. -/
theorem compiler {a : Model} (hw : Builder a) : Compiler H S a := by
  obtain ⟨f,hf,runf⟩ := hw
  refine ⟨f,hf,fun x => ?_⟩
  obtain ⟨i,hi⟩ := build_result x a
  refine ⟨i,fun z => ?_⟩
  obtain ⟨M,hm,he⟩ := hi z
  exact ⟨M,hm,by rw [← coordinates_source,runf,he]⟩

theorem member [Nonempty S] (a : Model) (lp : PolynomialLP) (hw : Builder a) :
    InNP (market H S a) := inNP a lp (compiler hw)


/-- The actual list written for a sample obeys the same bit budget as
the original LP, even though its row and column orders may differ. -/
theorem build_length (a : Model) (z : Word) :
    (build a (coordinates x) z).length ≤ lpLimit (N a x) := by
  obtain ⟨i,hi⟩ := build_result x a
  obtain ⟨M,⟨rows,cols,hb,ha⟩,he⟩ := hi z
  have fit : M.data.Fits (4*N a x+1) := by
    have q := widths a x (unpack i z)
    constructor
    · intro r c
      obtain ⟨u,rfl⟩ := rows.surjective r
      obtain ⟨v,rfl⟩ := cols.surjective c
      rw [← ha]
      exact q.1 _ _
    · intro r
      obtain ⟨u,rfl⟩ := rows.surjective r
      rw [← hb]
      exact q.2 _
  rw [he]
  apply (matrix_length fit).trans
  rw [← card_congr rows,← card_congr cols]
  simp only [Test.result,card_option,card_prod,card_bool,lpLimit]
  have hr : card (test a x).R ≤ 5*(N a x)^5 := guess_size a x
  have hv := variable_bound a x
  gcongr

end
end Equilibrium.Complexity.MatrixOrder

