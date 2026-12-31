import Equilibrium.IntegralPT
import Equilibrium.UniformOrder

/-! Common subroutines for the monotone-clause transformation. -/
namespace Equilibrium.Complexity.Mono
open Reductions MatrixOrder Reduction
noncomputable section

abbrev AtomAt (v c : ℕ) := Atom (Idx v) (Idx c)
abbrev VarAt (v c : ℕ) := Copy (Idx v) (Idx c)
abbrev RowAt (v c : ℕ) := Row (Idx v) (Idx c)

def atoms (v c : ℕ) := ((finList (v+1)).sum (finList (c+1))).opt
def vars (v c : ℕ) := (atoms v c).prod Listing.bool
def rows (v c : ℕ) := ((finList (c+1)).prod Listing.bool).sum (atoms v c)

variable {X Y : Type} {x : X → Word} {y : Y → Word} {v c : X → ℕ}

inductive At (x : X → Word) {v c : X → ℕ} : ((i : X) → AtomAt (v i) (c i)) → Prop
  | none : At x (v:=v) (c:=c) (fun _ => Option.none)
  | left (a : (i : X) → Idx (v i)) (h : Index x a) :
      At x (v:=v) (c:=c) (fun i => some (.inl (a i)))
  | right (a : (i : X) → Idx (c i)) (h : Index x a) :
      At x (v:=v) (c:=c) (fun i => some (.inr (a i)))

inductive Var (x : X → Word) {v c : X → ℕ} : ((i : X) → VarAt (v i) (c i)) → Prop
  | mk (a : (i : X) → AtomAt (v i) (c i)) (h : At x a) (b : Bool) :
      Var x (v:=v) (c:=c) (fun i => (a i,b))

inductive Cl (x : X → Word) {v c : X → ℕ} : ((i : X) → RowAt (v i) (c i)) → Prop
  | mk (a : (i : X) → Idx (c i)) (h : Index x a) (b : Bool) :
      Cl x (v:=v) (c:=c) (fun i => .inl (a i,b))
  | extra (a : (i : X) → AtomAt (v i) (c i)) (h : At x a) :
      Cl x (v:=v) (c:=c) (fun i => .inr (a i))

variable {a : (i : X) → AtomAt (v i) (c i)}
    {z : (i : X) → VarAt (v i) (c i)} {r : (i : X) → RowAt (v i) (c i)}

theorem At.down (h : At x a) (u : Y → X) (hu : PT y (fun i => x (u i))) :
    At y (fun i => a (u i)) := by
  cases h with
  | none => exact .none
  | left _ h => exact .left _ (h.down u hu)
  | right _ h => exact .right _ (h.down u hu)

theorem Var.down (h : Var x z) (u : Y → X) (hu : PT y (fun i => x (u i))) :
    Var y (fun i => z (u i)) := by
  cases h with | mk _ h b => exact .mk _ (h.down u hu) b

theorem Cl.down (h : Cl x r) (u : Y → X) (hu : PT y (fun i => x (u i))) :
    Cl y (fun i => r (u i)) := by
  cases h with
  | mk _ h b => exact .mk _ (h.down u hu) b
  | extra _ h => exact .extra _ (h.down u hu)

abbrev mq {v c : ℕ} (l : Idx v) (b : Bool) (r : RowAt v c) := mono (fun _ _ => (l,b)) r

theorem Cl.literal (h : Cl x r) {l : (i : X) → Idx (v i)} (hl : Index x l) (b : Bool) (j : Pos) :
    Var x (fun i => mq (l i) b (r i) j) := by
  cases h with
  | mk a ha s =>
    cases s <;> cases j <;> first
      | exact .mk _ (.left _ hl) b
      | exact .mk _ (.right _ ha) false
      | exact .mk _ (.right _ ha) true
      | exact .mk _ .none true
  | extra a ha =>
    cases j <;> first | exact .mk _ ha true | exact .mk _ ha false

def addr {c : ℕ} (j : Option (Idx c × Pos)) :=
  j.elim [false] fun ij => true :: (unary ij.1.val ++ unary (tag ij.2))

theorem Cl.query (h : Cl x r) (j : Pos) :
    PT x (fun i => addr (D.RankLocal.source (r i) j)) := by
  cases h with
  | mk a ha s =>
    have p (k : Pos) := (PT.const x [true]).append
      (PT.append (f:=fun i => unary (a i).val) ha (numPT x (tag k)))
    cases s <;> cases j <;> first | exact PT.const x [false] | exact p .a | exact p .b | exact p .c
  | extra _ _ => exact PT.const x [false]

theorem atomLoop (hv : PN x v) (hc : PN x c)
    (f : ∀ i, AtomAt (v i) (c i) → Word)
    (body : ∀ {Y : Type} (y : Y → Word) (u : Y → X), PT y (fun i => x (u i)) →
      ∀ a : ∀ i, AtomAt (v (u i)) (c (u i)), At y a → PT y (fun i => f (u i) (a i))) :
    PT x (fun i => chunks (atoms (v i) (c i)).items (f i)) := by
  simp only [atoms,chunks_opt,chunks_sum]
  refine PT.append (body x id (PT.refl _) _ .none) (PT.append ?_ ?_)
  · apply singleLoop (hv.add (numPT x 1))
    intro Y y u hu j hj
    exact body y u hu _ (.left j hj)
  · apply singleLoop (hc.add (numPT x 1))
    intro Y y u hu j hj
    exact body y u hu _ (.right j hj)

theorem varLoop (hv : PN x v) (hc : PN x c)
    (f : ∀ i, VarAt (v i) (c i) → Word)
    (body : ∀ {Y : Type} (y : Y → Word) (u : Y → X), PT y (fun i => x (u i)) →
      ∀ a : ∀ i, VarAt (v (u i)) (c (u i)), Var y a → PT y (fun i => f (u i) (a i))) :
    PT x (fun i => chunks (vars (v i) (c i)).items (f i)) := by
  simp only [vars,chunks_prod,chunks_bool]
  apply atomLoop hv hc
  intro Y y u hu j hj
  exact (body y u hu _ (.mk j hj false)).append (body y u hu _ (.mk j hj true))

theorem rowLoop (hv : PN x v) (hc : PN x c)
    (f : ∀ i, RowAt (v i) (c i) → Word)
    (body : ∀ {Y : Type} (y : Y → Word) (u : Y → X), PT y (fun i => x (u i)) →
      ∀ a : ∀ i, RowAt (v (u i)) (c (u i)), Cl y a → PT y (fun i => f (u i) (a i))) :
    PT x (fun i => chunks (rows (v i) (c i)).items (f i)) := by
  simp only [rows,chunks_sum,chunks_prod,chunks_bool]
  apply PT.append
  · apply singleLoop (hc.add (numPT x 1))
    intro Y y u hu j hj
    exact (body y u hu _ (.mk j hj false)).append (body y u hu _ (.mk j hj true))
  · apply atomLoop hv hc
    intro Y y u hu j hj
    exact body y u hu _ (.extra j hj)

theorem varCount (hv : PN x v) (hc : PN x c) :
    PN x (fun i => Fintype.card (VarAt (v i) (c i))) := by
  simp only [VarAt,Copy,Atom,Idx,Fintype.card_prod,Fintype.card_option,
    Fintype.card_sum,Fintype.card_fin,Fintype.card_bool]
  exact (((hv.add (numPT _ 1)).add (hc.add (numPT _ 1))).add (numPT _ 1)).mul (numPT _ 2)

theorem rowCount (hv : PN x v) (hc : PN x c) :
    PN x (fun i => Fintype.card (RowAt (v i) (c i))) := by
  simp only [RowAt,Row,Atom,Idx,Fintype.card_prod,Fintype.card_option,
    Fintype.card_sum,Fintype.card_fin,Fintype.card_bool]
  exact ((hc.add (numPT _ 1)).mul (numPT _ 2)).add
    (((hv.add (numPT _ 1)).add (hc.add (numPT _ 1))).add (numPT _ 1))

theorem encode {H S : Type} [Fintype H] [Fintype S] (D : Family H S) (m : Model)
    (count : PN x (fun i => Fintype.card (D (v i) (c i)).D))
    (body : PT x (fun i => chunks ((D (v i) (c i)).lookup m).cells Cell.code)) :
    PT x (fun i => ((D (v i) (c i)).lookup m).code) := by
  have hp : PT x (fun i => ((D (v i) (c i)).lookup m).pre) :=
    (PT.const x (unary (Fintype.card H) ++ unary (Fintype.card S))).append count
  refine PT.append (hp.delimit.append ?_) body
  simp only [Design.lookup,List.length_map,dates,Finset.length_toList,Finset.card_univ]
  exact count

end
end Equilibrium.Complexity.Mono
