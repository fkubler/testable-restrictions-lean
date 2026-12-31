import Equilibrium.Loops
import Equilibrium.AddressPT

/-! Row iteration and guess positions for the separable and common-belief
verifiers. The two orientations of each row use the same guessed bit. -/
namespace Equilibrium.Complexity.MatrixOrder.Sep
open Certificates GeneralEntry

variable {X Y : Type}
abbrev Rows (h t s : ℕ) := Option (SepRows (Fin h) (Fin t) (Fin s) × Bool)

inductive Good (x : X → Word) (h t s : X → ℕ) : (∀ i, Rows (h i) (t i) (s i)) → Prop
  | start : Good x h t s (fun _ => none)
  | qty {a : ∀ i, Fin (h i)} {u : ∀ i, Fin (t i)} {j : ∀ i, Fin (s i)}
      (ha : Index x a) (hu : Index x u) (hj : Index x j) (b : Bool) :
      Good x h t s (fun i => some (.inl (.inl (a i,u i,j i)),b))
  | supply {u : ∀ i, Fin (t i)} {j : ∀ i, Fin (s i)}
      (hu : Index x u) (hj : Index x j) (b : Bool) :
      Good x h t s (fun i => some (.inl (.inr (.inl (u i,j i))),b))
  | money {a : ∀ i, Fin (h i)} {u : ∀ i, Fin (t i)}
      (ha : Index x a) (hu : Index x u) (b : Bool) :
      Good x h t s (fun i => some (.inl (.inr (.inr (a i,u i))),b))
  | pos {a : ∀ i, Fin (h i)} {u : ∀ i, Fin (t i)}
      (ha : Index x a) (hu : Index x u) (b : Bool) :
      Good x h t s (fun i => some (.inr (.inl (a i,u i)),b))
  | cmp {a : ∀ i, Fin (h i)} {u v : ∀ i, Fin (t i)} {j k : ∀ i, Fin (s i)}
      (ha : Index x a) (hu : Index x u) (hj : Index x j) (hv : Index x v) (hk : Index x k)
      (b : Bool) : Good x h t s (fun i => some (.inr (.inr (a i,u i,j i,v i,k i)),b))

variable {x : X → Word} {h t s : X → ℕ}

theorem Good.down {r : ∀ i, Rows (h i) (t i) (s i)} (hr : Good x h t s r)
    {y : Y → Word} (u : Y → X) (hu : PT y (fun i => x (u i))) :
    Good y (h ∘ u) (t ∘ u) (s ∘ u) (fun i => r (u i)) := by
  cases hr with
  | start => exact .start
  | qty a b c k => exact .qty (a.down u hu) (b.down u hu) (c.down u hu) k
  | supply a b k => exact .supply (a.down u hu) (b.down u hu) k
  | money a b k => exact .money (a.down u hu) (b.down u hu) k
  | pos a b k => exact .pos (a.down u hu) (b.down u hu) k
  | cmp a b c d e k => exact .cmp (a.down u hu) (b.down u hu) (c.down u hu) (d.down u hu) (e.down u hu) k

def rowList (h t s : ℕ) := ((sepList h t s).prod Listing.bool).opt

theorem rowsPT {f : ∀ i, Rows (h i) (t i) (s i) → Word}
    (hh : PN x h) (ht : PN x t) (hs : PN x s)
    (body : ∀ {Y : Type} (y : Y → Word) (u : Y → X), PT y (fun i => x (u i)) →
      ∀ j : (i : Y) → Rows (h (u i)) (t (u i)) (s (u i)), Good y (h ∘ u) (t ∘ u) (s ∘ u) j →
      PT y (fun i => f (u i) (j i))) :
    PT x (fun i => chunks (rowList (h i) (t i) (s i)).items (f i)) := by
  simp only [rowList,sepList,baseList,chunks_opt,chunks_prod,chunks_sum,chunks_bool]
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
  · apply PT.append
    · apply loop₂ hh ht
      intro Y y u hu a b ha hb
      exact (body _ _ hu _ (.pos ha hb false)).append (body _ _ hu _ (.pos ha hb true))
    · apply loop₃ hh ht hs
      intro Y y u hu a b c ha hb hc
      apply loop₂ (pn_lift ht u hu) (pn_lift hs u hu)
      intro Z z v hv d e hd he
      have g (k : Bool) := body z (u ∘ v) (pt_lift hu v hv) _
        (.cmp (ha.down v hv) (hb.down v hv) (hc.down v hv) hd he k)
      exact (g false).append (g true)

theorem sizesPT (hh : PN x h) (ht : PN x t) (hs : PN x s) :
    PN x (fun i => (rowList (h i) (t i) (s i)).items.length) ∧
    PN x (fun i => (varList (h i) (t i) (s i)).opt.items.length) := by
  simp only [Listing.count,Fintype.card_option,Fintype.card_prod,Fintype.card_bool,
    SepRows,BaseRows,Var,Fintype.card_sum,Fintype.card_fin]
  constructor <;> repeat' first | assumption | apply PN.add | apply PN.mul | apply numPT

variable {z : X → Word} {r : ∀ i, Rows (h i) (t i) (s i)}

def guess {u v w : ℕ} (word : Word) : Rows u v w → Bool
  | none => false
  | some (a,_) => select (sepList u v w).items word a

private theorem some_guess (hz : PT x z)
    (r : ∀ i, SepRows (Fin (h i)) (Fin (t i)) (Fin (s i))) (b : Bool)
    (hr : PN x (fun i => sepIndex (r i))) :
    PB x (fun i => guess (z i) (some (r i,b))) := by
  simp only [guess,select_sep]
  exact hz.getBit hr

theorem guessPT (hr : Good x h t s r) (hz : PT x z)
    (hh : PN x h) (ht : PN x t) (hs : PN x s) :
    PB x (fun i => guess (z i) (r i)) := by
  have base := (((hh.mul ht).mul hs).add (ht.mul hs)).add (hh.mul ht)
  cases hr with
  | start => exact PT.const x [false]
  | qty ha hu hj b =>
    apply some_guess hz _ b
    exact (((PN.mul ha ht).add hu).mul hs).add hj
  | supply hu hj b =>
    apply some_guess hz _ b
    exact (((hh.mul ht).mul hs).add (PN.mul hu hs)).add hj
  | money ha hu b =>
    apply some_guess hz _ b
    exact ((((hh.mul ht).mul hs).add (ht.mul hs)).add (PN.mul ha ht)).add hu
  | pos ha hu b =>
    apply some_guess hz _ b
    exact (base.add (PN.mul ha ht)).add hu
  | cmp ha hu hj hv hk b =>
    apply some_guess hz _ b
    have d := (((PN.mul ha ht).add hu).mul hs).add hj
    exact (((base.add (hh.mul ht)).add (((d.mul ht).add hv).mul hs))).add hk

end Equilibrium.Complexity.MatrixOrder.Sep
