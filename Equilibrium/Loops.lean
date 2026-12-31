import Equilibrium.Layout
import Equilibrium.UnaryOps
/-! An implementation of the loop nest that emits the general LP. -/
namespace Equilibrium.Complexity.MatrixOrder
open GeneralEntry Certificates

variable {X : Type} {x : X → Word} {h t s : X → ℕ}

theorem loop₂ {f : ∀ i, Fin (h i) → Fin (t i) → Word} (hh : PN x h) (ht : PN x t)
    (body : ∀ {Y : Type} (y : Y → Word) (u : Y → X), PT y (fun i => x (u i)) →
      ∀ (a : (i : Y) → Fin (h (u i))) (b : (i : Y) → Fin (t (u i))),
        Index y a → Index y b → PT y (fun i => f (u i) (a i) (b i))) :
    PT x (fun i => chunks (finList (h i)).items (fun a =>
      chunks (finList (t i)).items (f i a))) := by
  apply singleLoop hh
  intro Y y u hu j hj
  apply singleLoop (pn_lift ht u hu)
  intro Z z v hv l hl
  exact body _ (u ∘ v) (pt_lift hu v hv) _ _ (hj.down v hv) hl

theorem loop₃ {f : ∀ i, Fin (h i) → Fin (t i) → Fin (s i) → Word}
    (hh : PN x h) (ht : PN x t) (hs : PN x s)
    (body : ∀ {Y : Type} (y : Y → Word) (u : Y → X), PT y (fun i => x (u i)) →
      ∀ (a : (i : Y) → Fin (h (u i))) (b : (i : Y) → Fin (t (u i))) (c : (i : Y) → Fin (s (u i))),
        Index y a → Index y b → Index y c → PT y (fun i => f (u i) (a i) (b i) (c i))) :
    PT x (fun i => chunks (finList (h i)).items (fun a =>
      chunks (finList (t i)).items (fun b => chunks (finList (s i)).items (f i a b)))) := by
  apply singleLoop hh
  intro Y y u hu j hj
  apply loop₂ (pn_lift ht u hu) (pn_lift hs u hu)
  intro Z z v hv l k hl hk
  exact body _ (u ∘ v) (pt_lift hu v hv) _ _ _ (hj.down v hv) hl hk

def stream (h t s : ℕ) (f : Cols h t s → Word) :=
  f none ++ chunks (varList h t s).opt.items (fun j => f (some j))

theorem colsPT {f : ∀ i, Cols (h i) (t i) (s i) → Word} (hh : PN x h) (ht : PN x t) (hs : PN x s)
    (body : ∀ {Y : Type} (y : Y → Word) (u : Y → X), PT y (fun i => x (u i)) →
      ∀ j : (i : Y) → Cols (h (u i)) (t (u i)) (s (u i)), ColOK y (h ∘ u) (t ∘ u) (s ∘ u) j →
      PT y (fun i => f (u i) (j i))) :
    PT x (fun i => stream (h i) (t i) (s i) (f i)) := by
  simp only [stream,varList,chunks_opt,chunks_sum,chunks_prod]
  apply PT.append (body x id (PT.refl x) _ .rhs)
  apply PT.append (body x id (PT.refl x) _ .scale)
  apply PT.append
  · apply loop₃ hh ht hs
    intro Y y u hu a b c ha hb hc
    exact body _ _ hu _ (.qty ha hb hc)
  · apply loop₂ hh ht
    intro Y y u hu a b ha hb
    exact body _ _ hu _ (.rank ha hb)


def rowList (h t s : ℕ) := ((genList h t s).prod Listing.bool).opt

theorem rowsPT {f : ∀ i, Rows (h i) (t i) (s i) → Word}
    (hh : PN x h) (ht : PN x t) (hs : PN x s)
    (body : ∀ {Y : Type} (y : Y → Word) (u : Y → X), PT y (fun i => x (u i)) →
      ∀ j : (i : Y) → Rows (h (u i)) (t (u i)) (s (u i)), RowOK y (h ∘ u) (t ∘ u) (s ∘ u) j →
      PT y (fun i => f (u i) (j i))) :
    PT x (fun i => chunks (rowList (h i) (t i) (s i)).items (f i)) := by
  simp only [rowList,genList,baseList,chunks_opt,chunks_prod,chunks_sum,chunks_bool]
  apply PT.append (body x id (PT.refl x) _ .start)
  apply PT.append
  · apply PT.append
    · apply loop₃ hh ht hs
      intro Y y u hu a b c ha hb hc
      exact (body _ _ hu _ (.qty ha hb hc false)).append (body _ _ hu _ (.qty ha hb hc true))
    · apply PT.append
      · apply loop₂ ht hs
        intro Y y u hu a b ha hb
        exact (body _ _ hu _ (.supply ha hb false)).append (body _ _ hu _ (.supply ha hb true))
      · apply loop₂ hh ht
        intro Y y u hu a b ha hb
        exact (body _ _ hu _ (.money ha hb false)).append (body _ _ hu _ (.money ha hb true))
  · apply loop₃ hh ht ht
    intro Y y u hu a b c ha hb hc
    have r (k l : Bool) := body _ _ hu _ (.cmp ha hb hc k l)
    exact ((r false false).append (r false true)).append ((r true false).append (r true true))

theorem numPT (x : X → Word) (n : ℕ) : PN x (fun _ => n) := PT.const x (unary n)

theorem sizesPT (hh : PN x h) (ht : PN x t) (hs : PN x s) :
    PN x (fun i => (rowList (h i) (t i) (s i)).items.length) ∧
    PN x (fun i => (varList (h i) (t i) (s i)).opt.items.length) := by
  simp only [Listing.count,Fintype.card_option,Fintype.card_prod,Fintype.card_bool,
    GeneralRows,BaseRows,Var,Fintype.card_sum,Fintype.card_fin]
  constructor <;> repeat' first | assumption | apply PN.add | apply PN.mul | apply numPT


structure Raw where
  h : ℕ
  t : ℕ
  s : ℕ
  l : Input h t s
  z : Word
def Raw.code (d : Raw) := pair (header d.h d.s d.t ++ (fields d.l).flatten) d.z

theorem parse :
    PN Raw.code Raw.h ∧ PN Raw.code Raw.t ∧ PN Raw.code Raw.s ∧
    PT Raw.code (fun d => (fields d.l).flatten) ∧ PT Raw.code Raw.z := by
  let f (d : Raw) := header d.h d.s d.t ++ (fields d.l).flatten
  have ht := PT.refl Raw.code
  have left := PT.left (f := f) (g := Raw.z) ht
  have right := PT.right (f := f) (g := Raw.z) ht
  simp only [f,header,List.append_assoc] at left
  have r := PT.natTail (n := Raw.h) left
  have u := PT.natTail (n := Raw.s) r
  exact ⟨PT.natHead left, PT.natHead u, PT.natHead r, PT.natTail u, right⟩

theorem copy_of_cells
    (fieldProgram : ∀ {Y : Type} (y : Y → Word) (u : Y → Raw), PT y (fun i => (u i).code) →
      ∀ (r : ∀ i, Rows (u i).h (u i).t (u i).s) (j : ∀ i, Cols (u i).h (u i).t (u i).s),
        RowOK y (Raw.h ∘ u) (Raw.t ∘ u) (Raw.s ∘ u) r →
        ColOK y (Raw.h ∘ u) (Raw.t ∘ u) (Raw.s ∘ u) j →
        PT y (fun i => (instruction (r i) (j i)
          (guessBit (select (genList (u i).h (u i).t (u i).s).items (u i).z) (r i))).write
            (fields (u i).l))) :
    CopyBuilder := by
  suffices PT Raw.code (fun d => write d.h d.t d.s (fields d.l) d.z) by
    obtain ⟨f,hf,out⟩ := this
    exact ⟨f,hf,fun {h t s} l z => out ⟨h,t,s,l,z⟩⟩
  obtain ⟨hh,ht,hs,_⟩ := parse
  obtain ⟨a,b⟩ := sizesPT hh ht hs
  unfold write
  apply PT.append (PT.append a b)
  apply rowsPT hh ht hs
  intro Y y u hu r hr
  apply colsPT (f := fun i j => (instruction (r i) j (guessBit (select (genList (u i).h (u i).t (u i).s).items (u i).z) (r i))).write (fields (u i).l)) (pn_lift hh u hu) (pn_lift ht u hu) (pn_lift hs u hu)
  intro Z z v hv j hj
  exact fieldProgram z (u ∘ v) (pt_lift hu v hv) _ _ (hr.down v hv) hj

end Equilibrium.Complexity.MatrixOrder
