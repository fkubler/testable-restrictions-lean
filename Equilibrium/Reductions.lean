import Equilibrium.Supporting
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option

/-!
# Logical parts of the reductions

The vertex types have distinct constructors for occurrences. Repeated variables
in a triple therefore do not identify vertices. A path is always nonempty.
Colorability means that neither color induces a directed closed walk.
The final reduction proves equivalence between a signed 3-SAT instance and
the two-consumer, three-state expected utility problem. Size estimates are
included. No claims are made here about running times or complexity classes.
-/

namespace Equilibrium.Reductions

variable {X C V : Type}

/-- Positions of the three occurrences of a clause. -/
inductive Pos where
  | a | b | c
  deriving DecidableEq

def Pos.next : Pos → Pos
  | .a => .b
  | .b => .c
  | .c => .a

def NAE (a b c : Bool) : Prop := ¬ (a = b ∧ b = c)

def Satisfies (F : C → Pos → X) (v : X → Bool) : Prop :=
  ∀ i, NAE (v (F i .a)) (v (F i .b)) (v (F i .c))

def Satisfiable (F : C → Pos → X) : Prop := ∃ v, Satisfies F v

/-- The private-variable transformation with the global Boolean fixed to false. -/
theorem clause_split (a b c : Bool) :
    (a = true ∨ b = true ∨ c = true) ↔
      ∃ z, NAE a b z ∧ NAE (!z) c false := by
  cases a <;> cases b <;> cases c <;> simp [NAE, Bool.exists_bool]

theorem flip_invariant (a b c : Bool) : NAE (!a) (!b) (!c) ↔ NAE a b c := by
  simp [NAE]

theorem sign_pair (a b : Bool) : NAE a b b ↔ b = !a := by
  cases a <;> cases b <;> simp [NAE]

/-- A directed path of positive length, with repetitions allowed. -/
inductive Walk (R : V → V → Prop) : V → V → Prop where
  | one {x y} : R x y → Walk R x y
  | more {x y z} : R x y → Walk R y z → Walk R x z

variable {R S : V → V → Prop}

theorem Walk.first {x y} (w : Walk R x y) : ∃ t, R x t := by
  cases w with
  | one e => exact ⟨_, e⟩
  | more e _ => exact ⟨_, e⟩

theorem Walk.last {x y} (w : Walk R x y) : ∃ s, R s y := by
  induction w with
  | one e => exact ⟨_, e⟩
  | more _ _ ih => exact ih

theorem Walk.map {x y} (w : Walk R x y) (f : ∀ a b, R a b → S a b) : Walk S x y := by
  induction w with
  | one e => exact .one (f _ _ e)
  | more e _ ih => exact .more (f _ _ e) ih

def MonoEdge (R : V → V → Prop) (v : V → Bool) (h : Bool) (s t : V) :=
  R s t ∧ v s = h ∧ v t = h

def Valid (R : V → V → Prop) (v : V → Bool) : Prop :=
  ∀ h x, ¬ Walk (MonoEdge R v h) x x

def Colorable (R : V → V → Prop) : Prop := ∃ v, Valid R v

variable {v : V → Bool}

theorem Valid.opposite (hv : Valid R v) {a b : V} (e : R a b) (f : R b a) :
    v a ≠ v b := by
  intro eq
  exact hv (v b) a (.more ⟨e, eq, rfl⟩ (.one ⟨f, rfl, eq⟩))

theorem Valid.triangle (hv : Valid R v) {a b c : V} (e : R a b) (f : R b c) (g : R c a) :
    NAE (v a) (v b) (v c) := by
  rintro ⟨ab, bc⟩
  exact hv (v b) a (.more ⟨e, ab, rfl⟩ (.more ⟨f, rfl, bc.symm⟩ (.one ⟨g, bc.symm, ab⟩)))

private theorem bool_link {a b c : Bool} (h : a ≠ b) (k : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- If all equal-color edges are in disjoint nonconstant clause triangles,
there cannot be a monochromatic closed walk. -/
theorem valid_of_triangles (occ : C → Pos → V)
    (inj : ∀ i j k l, occ i j = occ k l → i = k ∧ j = l)
    (sat : ∀ i, NAE (v (occ i .a)) (v (occ i .b)) (v (occ i .c)))
    (edges : ∀ a b, R a b → v a = v b → ∃ i j, a = occ i j ∧ b = occ i j.next) :
    Valid R v := by
  intro h x w
  obtain ⟨s, es, hs, hx⟩ := w.last
  obtain ⟨t, et, _, ht⟩ := w.first
  obtain ⟨i, j, rfl, rfl⟩ := edges s x es (hs.trans hx.symm)
  obtain ⟨k, l, e, rfl⟩ := edges _ t et (hx.trans ht.symm)
  obtain ⟨rfl, rfl⟩ := inj i j.next k l e
  apply sat i
  cases j <;> simp only [Pos.next] at * <;> exact ⟨by solve | exact hs.trans hx.symm | exact hx.trans ht.symm | exact ht.trans hs.symm,
    by solve | exact hs.trans hx.symm | exact hx.trans ht.symm | exact ht.trans hs.symm⟩

/-! ## Appendix N. The own-group / companion construction -/

namespace N

inductive Node (X C : Type) where
  | anchor (x : X)
  | partner (i : C) (j : Pos)
  | occ (i : C) (j : Pos)

open Node

/-- The arrow to the companion group includes *all* occurrences of a variable. -/
inductive Edge (F : C → Pos → X) : Node X C → Node X C → Prop
  | anchorOut (i j) : Edge F (anchor (F i j)) (partner i j)
  | partnerIn (i j) : Edge F (partner i j) (anchor (F i j))
  | partnerOut (i j) : Edge F (partner i j) (occ i j)
  | occOut (i j k l) (same : F i j = F k l) : Edge F (occ i j) (partner k l)
  | clause (i j) : Edge F (occ i j) (occ i j.next)

variable {F : C → Pos → X}

def paint (F : C → Pos → X) (v : X → Bool) : Node X C → Bool
  | anchor x => v x
  | occ i j => v (F i j)
  | partner i j => !(v (F i j))

theorem read (c : Node X C → Bool) (hc : Valid (Edge F) c) :
    Satisfies F (fun x => c (anchor x)) := by
  have eq : ∀ i j, c (occ i j) = c (anchor (F i j)) := fun i j =>
    bool_link (hc.opposite (.occOut i j i j rfl) (.partnerOut i j))
      (hc.opposite (.partnerIn i j) (.anchorOut i j))
  intro i
  change NAE (c _) (c _) (c _)
  rw [← eq, ← eq, ← eq]
  exact hc.triangle (.clause i .a) (.clause i .b) (.clause i .c)

theorem write (v : X → Bool) (hv : Satisfies F v) : Valid (Edge F) (paint F v) := by
  apply valid_of_triangles (fun i j => occ i j)
  · intro i j k l e
    simpa using e
  · exact hv
  · intro a b e he
    cases e with
    | clause i j => exact ⟨i,j,rfl,rfl⟩
    | occOut i j k l same => simp [paint, same] at he
    | _ => simp [paint] at he

/-- Claim N.1, for an arbitrary collection of triples. -/
theorem graph_iff (F : C → Pos → X) : Colorable (Edge F) ↔ Satisfiable F := by
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨_, read c hc⟩
  · rintro ⟨v,hv⟩
    exact ⟨_, write v hv⟩

end N


/-! ## Appendix K. The five-pair chain with both link types -/

namespace K

inductive Pair where
  | m1 | m2 | m3 | m4 | m5
  deriving DecidableEq

open Pair

def slot : Pos → Pair
  | .a => m1
  | .b => m3
  | .c => m5

inductive Bridge where
  | b12 | b21 | b34 | b43
  deriving DecidableEq

def Bridge.src : Bridge → Pair
  | .b12 => m1
  | .b21 => m2
  | .b34 => m3
  | .b43 => m4

def Bridge.rev : Bridge → Bridge
  | .b12 => .b21
  | .b21 => .b12
  | .b34 => .b43
  | .b43 => .b34

inductive Aux where
  | u23 | u32 | u45 | u54
  deriving DecidableEq

def Aux.src : Aux → Pair
  | .u23 => m2
  | .u32 => m3
  | .u45 => m4
  | .u54 => m5

def Aux.rev : Aux → Aux
  | .u23 => .u32
  | .u32 => .u23
  | .u45 => .u54
  | .u54 => .u45

def goods : Pair → Pos × Pos × Pos
  | m1 => (.c, .b, .a)
  | m2 => (.a, .b, .c)
  | m3 => (.a, .c, .b)
  | m4 => (.b, .c, .a)
  | m5 => (.b, .a, .c)

theorem goods_distinct (p : Pair) : (goods p).1 ≠ (goods p).2.1 ∧
    (goods p).2.1 ≠ (goods p).2.2 ∧ (goods p).2.2 ≠ (goods p).1 := by
  cases p <;> decide

theorem clause_goods (j : Pos) :
    (goods (slot j)).2.2 = j ∧ (goods (slot j)).2.1 = (goods (slot j.next)).2.2 := by
  cases j <;> exact ⟨rfl,rfl⟩

theorem bridge_goods (s : Bridge) : (goods s.src).2.2 = (goods s.rev.src).1 := by
  cases s <;> rfl

theorem aux_goods (s : Aux) : (goods s.src).2.1 = (goods s.rev.src).2.2 := by
  cases s <;> rfl

inductive Node (X C : Type) where
  | anchor (x : X) (p : Pair)
  | bridge (x : X) (s : Bridge)
  | aux (x : X) (s : Aux)
  | mate (x : X) (s : Aux)
  | occ (i : C) (j : Pos)
  | partner (i : C) (j : Pos)

open Node

def group (F : C → Pos → X) : Node X C → Option (X × Pair)
  | bridge x s => some (x,s.src)
  | mate x s => some (x,s.src)
  | partner i j => some (F i j,slot j)
  | _ => none

inductive Edge (F : C → Pos → X) : Node X C → Node X C → Prop
  | toAnchor (e x p) (h : group F e = some (x,p)) : Edge F e (anchor x p)
  | fromAnchor (e x p) (h : group F e = some (x,p)) : Edge F (anchor x p) e
  | toE (i j e) (h : group F e = some (F i j,slot j)) : Edge F (occ i j) e
  | back (i j) : Edge F (partner i j) (occ i j)
  | auxToE (x s e) (h : group F e = some (x,Aux.src s)) : Edge F (aux x s) e
  | auxBack (x s) : Edge F (mate x s) (aux x s)
  | cross (x : X) (s : Bridge) (e) (h : group F e = some (x,s.rev.src)) :
      Edge F (bridge x s) e
  | auxNext (x s) : Edge F (aux x s) (aux x s.rev)
  | clause (i j) : Edge F (occ i j) (occ i j.next)

variable {F : C → Pos → X} {c : Node X C → Bool}

theorem anchor_ne (hc : Valid (Edge F) c) {e x p} (h : group F e = some (x,p)) :
    c e ≠ c (anchor x p) := hc.opposite (.toAnchor _ _ _ h) (.fromAnchor _ _ _ h)

theorem occ_eq (hc : Valid (Edge F) c) (i j) :
    c (occ i j) = c (anchor (F i j) (slot j)) :=
  bool_link (hc.opposite (.toE i j (partner i j) rfl) (.back i j))
    (anchor_ne hc rfl)

theorem aux_eq (hc : Valid (Edge F) c) (x s) :
    c (aux x s) = c (anchor x s.src) :=
  bool_link (hc.opposite (.auxToE x s (mate x s) rfl) (.auxBack x s))
    (anchor_ne hc rfl)

theorem bridge_link (hc : Valid (Edge F) c) (x : X) (s : Bridge) :
    c (anchor x s.src) ≠ c (anchor x s.rev.src) := by
  have two : c (bridge x s) ≠ c (bridge x s.rev) :=
    hc.opposite (.cross x s (bridge x s.rev) rfl) (.cross x s.rev (bridge x s) (by cases s <;> rfl))
  have eq := bool_link two (anchor_ne hc (e := bridge x s.rev) (p := s.rev.src) (x := x) rfl)
  intro h
  exact anchor_ne hc (e := bridge x s) (p := s.src) (x := x) rfl (eq.trans h.symm)

theorem aux_link (hc : Valid (Edge F) c) (x : X) (s : Aux) :
    c (anchor x s.src) ≠ c (anchor x s.rev.src) := by
  rw [← aux_eq hc x s, ← aux_eq hc x s.rev]
  apply hc.opposite (.auxNext x s)
  cases s <;> apply Edge.auxNext


theorem read (c : Node X C → Bool) (hc : Valid (Edge F) c) :
    Satisfies F (fun x => c (anchor x m1)) := by
  have common (x : X) (j : Pos) : c (anchor x (slot j)) = c (anchor x m1) := by
    have e13 : c (anchor x m1) = c (anchor x m3) :=
      bool_link (bridge_link hc x .b12) (aux_link hc x .u23)
    have e35 : c (anchor x m3) = c (anchor x m5) :=
      bool_link (bridge_link hc x .b34) (aux_link hc x .u45)
    cases j
    · rfl
    · exact e13.symm
    · exact (e13.trans e35).symm
  have h (i j) := (occ_eq hc i j).trans (common _ j)
  intro i
  change NAE (c _) (c _) (c _)
  rw [← h, ← h, ← h]
  exact hc.triangle (.clause i .a) (.clause i .b) (.clause i .c)

def base (b : Bool) : Pair → Bool
  | m1 | m3 | m5 => b
  | m2 | m4 => !b

def paint (F : C → Pos → X) (v : X → Bool) : Node X C → Bool
  | anchor x p => base (v x) p
  | bridge x s => !(base (v x) s.src)
  | aux x s => base (v x) s.src
  | mate x s => !(base (v x) s.src)
  | occ i j => v (F i j)
  | partner i j => !(v (F i j))

theorem base_slot (b : Bool) (j : Pos) : base b (slot j) = b := by cases j <;> rfl

theorem paint_group (v : X → Bool) {e x p} (h : group F e = some (x,p)) :
    paint F v e = !(base (v x) p) := by
  cases e <;> simp [group] at h <;> obtain ⟨rfl,rfl⟩ := h <;> simp [paint,base_slot]

theorem write (v : X → Bool) (hv : Satisfies F v) : Valid (Edge F) (paint F v) := by
  apply valid_of_triangles (fun i j => occ i j)
  · intro i j k l e
    simpa using e
  · exact hv
  · intro a b e he
    cases e with
    | clause i j => exact ⟨i,j,rfl,rfl⟩
    | cross x s e h =>
      rw [paint_group v h] at he
      cases s <;> simp [paint, Bridge.src, Bridge.rev, base] at he
    | auxNext x s => cases s <;> simp [paint, Aux.src, Aux.rev, base] at he
    | auxToE _ _ _ h | toAnchor _ _ _ h | fromAnchor _ _ _ h | toE _ _ _ h =>
      rw [paint_group v h] at he
      simp [paint, base_slot] at he
    | _ => simp [paint] at he

/-- Claim K.1, including the auxiliary and bridge edges to entire groups. -/
theorem graph_iff (F : C → Pos → X) : Colorable (Edge F) ↔ Satisfiable F := by
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨_, read c hc⟩
  · rintro ⟨v,hv⟩
    exact ⟨_, write v hv⟩

end K


/-! ## Appendix D. Signed occurrences and the alternating path -/

namespace D

def alt (b : Bool) : ℕ → Bool
  | 0 => b
  | n+1 => !(alt b n)

def lit (b neg : Bool) := if neg then !b else b

theorem lit_alt (b s : Bool) (n : ℕ) : lit b (alt s n) = alt (lit b s) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [alt, alt, ← ih]
    cases alt s n <;> simp [lit]

theorem lit_inv (b s : Bool) : lit (lit b s) s = b := by cases s <;> simp [lit]

/-- Number the E vertices starting at zero. Dummies do not bear occurrences.
An embedding of the occurrence list with its intervening dummies is input
to this statement. Only the signs and index bounds matter for the proof. -/
structure Layout (F : C → Pos → X) (neg : C → Pos → Bool) where
  length : X → ℕ
  start : X → Bool
  idx : C → Pos → ℕ
  fits : ∀ i j, idx i j < length (F i j)
  signs : ∀ i j, neg i j = alt (start (F i j)) (idx i j)

def Sat (F : C → Pos → X) (neg : C → Pos → Bool) (v : X → Bool) :=
  ∀ i, NAE (lit (v (F i .a)) (neg i .a))
    (lit (v (F i .b)) (neg i .b)) (lit (v (F i .c)) (neg i .c))

/-- Indices beyond the ends of the paths give isolated vertices. -/
inductive Node (X C : Type) where
  | aux (x : X) (n : ℕ)
  | p (x : X) (n : ℕ)
  | q (x : X) (n : ℕ)
  | occ (i : C) (j : Pos)

open Node
variable {F : C → Pos → X} {neg : C → Pos → Bool}

inductive Link (L : Layout F neg) : Node X C → Node X C → Prop
  | attach (i j) : Link L (occ i j) (aux (F i j) (L.idx i j))
  | left (x n) (h : n+1 < L.length x) : Link L (aux x n) (p x n)
  | mid (x n) (h : n+1 < L.length x) : Link L (p x n) (q x n)
  | right (x n) (h : n+1 < L.length x) : Link L (q x n) (aux x (n+1))

def Edge (L : Layout F neg) (a b : Node X C) :=
  Link L a b ∨ Link L b a ∨ ∃ i j, a = occ i j ∧ b = occ i j.next

theorem link_ne {L : Layout F neg} {c : Node X C → Bool} (hc : Valid (Edge L) c)
    {a b} (e : Link L a b) : c a ≠ c b :=
  hc.opposite (Or.inl e) (Or.inr (Or.inl e))

theorem read (L : Layout F neg) (c : Node X C → Bool) (hc : Valid (Edge L) c) :
    Sat F neg (fun x => lit (!(c (aux x 0))) (L.start x)) := by
  have path (x : X) (n : ℕ) (hn : n < L.length x) :
      (!(c (aux x n))) = alt (!(c (aux x 0))) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have two := bool_link (link_ne hc (.left x n hn)) (link_ne hc (.mid x n hn))
      have three := link_ne hc (.right x n hn)
      rw [alt, ← ih (by omega), two]
      cases he : c (q x n) <;> cases hf : c (aux x (n+1)) <;> simp [he,hf] at three ⊢
  have val (i j) :
      lit (lit (!(c (aux (F i j) 0))) (L.start (F i j))) (neg i j) = c (occ i j) := by
    rw [L.signs, lit_alt, lit_inv, ← path _ _ (L.fits i j)]
    have ne := link_ne hc (.attach i j)
    cases hx : c (occ i j) <;> cases hy : c (aux (F i j) (L.idx i j)) <;> simp [hx,hy] at ne ⊢
  have tri (i j) : Edge L (occ i j) (occ i j.next) :=
    Or.inr (Or.inr ⟨i,j,rfl,rfl⟩)
  intro i
  simp only [val]
  exact hc.triangle (tri i .a) (tri i .b) (tri i .c)

def paint (F : C → Pos → X) (neg : C → Pos → Bool) (L : Layout F neg)
    (v : X → Bool) : Node X C → Bool
  | occ i j => lit (v (F i j)) (neg i j)
  | aux x n => !(alt (lit (v x) (L.start x)) n)
  | p x n => alt (lit (v x) (L.start x)) n
  | q x n => !(alt (lit (v x) (L.start x)) n)

theorem write (L : Layout F neg) (v : X → Bool) (hv : Sat F neg v) :
    Valid (Edge L) (paint F neg L v) := by
  have diff : ∀ a b, Link L a b → paint F neg L v a ≠ paint F neg L v b := by
    intro a b e
    cases e with
    | attach i j => simp [paint, L.signs i j, lit_alt]
    | _ => simp [paint, alt]
  apply valid_of_triangles (fun i j => occ i j)
  · intro i j k l e
    simpa using e
  · exact hv
  · intro a b e eq
    rcases e with h|h|h
    · exact False.elim (diff a b h eq)
    · exact False.elim (diff b a h eq.symm)
    · exact h

/-- Claim D.1, conditional on the placement of signs on alternating paths. -/
theorem graph_iff (L : Layout F neg) :
    Colorable (Edge L) ↔ ∃ v, Sat F neg v := by
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨_, read L c hc⟩
  · rintro ⟨v,hv⟩
    exact ⟨_, write L v hv⟩

/-- A simple layout for any bounded enumeration. Doubling the
positions leaves space for either sign of each occurrence. -/
def spaced (F : C → Pos → X) (neg : C → Pos → Bool)
    (m : ℕ) (order : C → Pos → ℕ) (bound : ∀ i j, order i j < m) : Layout F neg where
  length := fun _ => 2*m
  start := fun _ => false
  idx := fun i j => 2 * order i j + if neg i j then 1 else 0
  fits := by
    intro i j
    have := bound i j
    split <;> omega
  signs := by
    have even (n : ℕ) : alt false (2*n) = false := by
      induction n with
      | zero => rfl
      | succ n ih => simp [Nat.mul_succ, alt, ih]
    intro i j
    cases neg i j <;> simp [alt,even]


/-- Claim D.4. The hypotheses are the nesting of the two graphs, the
level drop on added edges, and symmetry of any original edge that rises.
No finiteness of the ambient vertex type is necessary. -/
theorem expansion_iff (level : V → ℕ) (sub : ∀ a b, R a b → S a b)
    (drop : ∀ a b, S a b → ¬ R a b → level b < level a)
    (rise : ∀ a b, R a b → level a < level b → R b a) (c : V → Bool) :
    Valid S c ↔ Valid R c := by
  constructor
  · intro hs h a w
    exact hs h a (w.map (fun x y e => ⟨sub x y e.1,e.2⟩))
  · intro hr h a w
    have classify (x y) (p : Walk (MonoEdge S c h) x y) :
        level y < level x ∨ (level y ≤ level x ∧ Walk (MonoEdge R c h) x y) := by
      have step (i j) (e : MonoEdge S c h i j) :
          level j < level i ∨ (level j ≤ level i ∧ MonoEdge R c h i j) := by
        by_cases f : R i j
        · have le : level j ≤ level i := Nat.le_of_not_gt (fun lt =>
            hr.opposite f (rise i j f lt) (e.2.1.trans e.2.2.symm))
          exact .inr ⟨le,f,e.2⟩
        · exact .inl (drop i j e.1 f)
      induction p with
      | one e =>
        rcases step _ _ e with hlt | ⟨hle,he⟩
        · exact .inl hlt
        · exact .inr ⟨hle,.one he⟩
      | more e _ ih =>
        rcases step _ _ e with hlt | ⟨hle,he⟩ <;> rcases ih with g | ⟨hl,hw⟩
        · exact .inl (lt_trans g hlt)
        · exact .inl (lt_of_le_of_lt hl hlt)
        · exact .inl (lt_of_lt_of_le g hle)
        · exact .inr ⟨le_trans hl hle, .more he hw⟩
    rcases classify a a w with f | ⟨_,q⟩
    · exact (lt_irrefl _ f)
    · exact hr h a q

end D


/-! ## Recovering a coloring from the marginal-utility inequalities -/

theorem valid_of_drop (c : V → Bool) (μ : Bool → V → ℝ)
    (decr : ∀ s t, R s t → μ (c t) t < μ (c t) s) :
    Valid R c := by
  intro h x w
  have fall (a b) (p : Walk (MonoEdge R c h) a b) : μ h b < μ h a := by
    induction p with
    | one e => rw [← e.2.2]; exact decr _ _ e.1
    | more e _ ih =>
      apply lt_trans ih
      rw [← e.2.2]
      exact decr _ _ e.1
  exact lt_irrefl _ (fall _ _ w)

/-- Even weak concavity forces the strict multiplier comparison. -/
theorem fall_of_premium {P δ m n : ℝ} (hp : 0 < P) (hd : 0 < δ) (hm : 0 < m)
    (hle : m * ((1+δ)*P) ≤ n*P) : m < n := by
  rw [← mul_assoc] at hle
  have h := le_of_mul_le_mul_right hle hp
  nlinarith [mul_pos hm hd]

namespace K

inductive Kind where
  | occurrence | eGroup | gGroup

def ownBudget : Kind → ℝ
  | .occurrence => 11
  | .eGroup => 42
  | .gGroup => 202

def targetBudget : Kind → ℝ
  | .occurrence => 4
  | .eGroup => 20
  | .gGroup => 80

/-- This incorporates the full 0.01 loss at the own date and 0.01
gain at a targeting date allowed by the positive-income extension. -/
theorem gap (k : Kind) {δ : ℝ} (h : δ ≤ 1/100) :
    2 * (1+δ) * (targetBudget k + 1/100) < ownBudget k - 1/100 := by
  cases k <;> simp only [targetBudget, ownBudget] <;> linarith

/-- Claim K.2 and the reverse direction of Corollary 2, starting from the
spending bounds for the two principal consumers. The input functions give
their actual purchases, indexed by group via the arrow's destination. -/
theorem extract {F : C → Pos → X} (k : Node X C → Kind)
    (P : Node X C → ℝ) (δ : ℝ) (x μ : Bool → Node X C → ℝ)
    (y : Bool → Node X C → Node X C → ℝ)
    (hp : ∀ t, 0 < P t) (hd : 0 < δ) (hd' : δ ≤ 1/100)
    (hm : ∀ h t, 0 < μ h t)
    (own : ∀ t, ownBudget (k t) - 1/100 ≤ ((1+δ)*P t) * (x true t + x false t))
    (target : ∀ h s t, Edge F s t → P t * y h s t ≤ targetBudget (k t) + 1/100)
    (slope : ∀ h s t, Edge F s t → y h s t < x h t →
      μ h t * ((1+δ)*P t) ≤ μ h s * P t) :
    Satisfiable F := by
  let c := fun t => if x true t < x false t then false else true
  have high (t) : x true t + x false t ≤ 2*x (c t) t := by
    unfold c
    split <;> linarith
  apply (graph_iff F).mp
  refine ⟨c, valid_of_drop c μ ?_⟩
  intro s t e
  apply fall_of_premium (hp t) hd (hm _ _)
  apply slope _ _ _ e
  by_contra! h
  have ht := target (c t) s t e
  have hx := high t
  have less : ((1+δ)*P t) * (x true t + x false t) ≤
      ((1+δ)*P t) * (2*y (c t) s t) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) (hp t).le)
  have cap := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*(1+δ) by linarith)
  linarith [gap (k t) hd', own t]

theorem extra_total {H L : ℝ} (hh : 2 < H) (hl : 0 < L) :
    (H-2)*L*(1/(100*H*L)) < 1/100 := by
  have hp : 0 < H := by linarith
  rw [← mul_div_assoc, mul_one, div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem extra_support {p q ε : ℝ} (hp : 0 < p) (hq : 0 < q) (he : 0 < ε)
    (lt : ε/q < ε/p) : (1/ε)*p < (1/ε)*q := by
  have h := (div_lt_div_iff₀ hq hp).mp lt
  exact mul_lt_mul_of_pos_left (lt_of_mul_lt_mul_left h he.le) (by positivity)

end K


namespace N

/-- Claim N.2 for any population. The two possible selections are named by
a Boolean. The lower bound is the own-group supply divided by H. The
target may be in a different state. -/
theorem extract {F : C → Pos → X} (H : ℝ) (hh : 0 < H)
    (P : Node X C → ℝ) (hp : ∀ t, 0 < P t) (c : Node X C → Bool)
    (x μ : Bool → Node X C → ℝ) (y : Bool → Node X C → Node X C → ℝ)
    (hm : ∀ h t, 0 < μ h t)
    (own : ∀ t, (6*H+1)/(H*P t) ≤ x (c t) t)
    (target : ∀ h s t, Edge F s t → y h s t ≤ 4/P t)
    (slope : ∀ h s t, Edge F s t → y h s t < x h t →
      μ h t * ((1+1/100)*P t) ≤ μ h s * P t) :
    Satisfiable F := by
  apply (graph_iff F).mp
  refine ⟨c, valid_of_drop c μ ?_⟩
  intro s t e
  apply fall_of_premium (hp t) (show (0:ℝ) < 1/100 by norm_num) (hm _ _)
  apply slope _ _ _ e
  apply lt_of_le_of_lt (target _ _ _ e)
  apply lt_of_lt_of_le _ (own t)
  rw [div_lt_div_iff₀ (hp t) (mul_pos hh (hp t))]
  nlinarith [hp t, mul_pos hh (hp t)]

/-- Claim N.4. The two cross-state comparisons preclude the same
consumer being chosen at the extra date and any earlier date. -/
theorem exclusion {m n p q : ℝ} (hm : 0 < m) (hn : 0 < n) (price : 2*p ≤ q)
    (first : 4*m < p*n) (second : q*n < 5*m) : False := by
  nlinarith [mul_le_mul_of_nonneg_right price hn.le]

theorem unknown_drop {m n a b : ℝ} (hm : 0 < m) (hn : 0 < n)
    (ha : 0 < a) (hb : 0 < b) (bound : a ≤ 1.001*b)
    (slope : 1.01*m/a < n/b) : m < n := by
  have e := (div_lt_div_iff₀ ha hb).mp slope
  have h := mul_le_mul_of_nonneg_left bound hn.le
  apply lt_of_mul_lt_mul_right _ hb.le
  nlinarith [mul_pos hm hb]

/-- Appendix O.1. The extra date exclusion also survives the two
belief-ratio errors. -/
theorem unknown_exclusion {m n p q a b c d : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hp : 0 < p) (price : 2*p ≤ q)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (err₁ : a ≤ 1.001*b) (err₂ : c ≤ 1.001*d)
    (first : 4*m/a < p*n/b) (second : q*n/c < 5*m/d) : False := by
  have hi : 4*m < 1.001*(p*n) := by
    apply lt_of_mul_lt_mul_right _ hb.le
    linarith [(div_lt_div_iff₀ ha hb).mp first,
      mul_le_mul_of_nonneg_left err₁ (mul_pos hp hn).le]
  have lo : q*n < 1.001*(5*m) := by
    apply lt_of_mul_lt_mul_right _ hd.le
    linarith [(div_lt_div_iff₀ hc hd).mp second,
      mul_le_mul_of_nonneg_left err₂ (show 0 ≤ 5*m by linarith)]
  linarith [mul_le_mul_of_nonneg_right price hn.le]

end N


/-! ## The four-good market from its price inequalities -/

namespace D

abbrev Bundle := Fin 4 → ℝ

def cost (p x : Bundle) : ℝ :=
  p 0 * x 0 + p 1 * x 1 + p 2 * x 2 + p 3 * x 3

/-- D.6. The parabola for the separating bundle gives unit cost on
the diagonal and a strict gap off it. -/
theorem parabola {z w : ℝ} (hw : 0 < 1-w^2) :
    z*((1-2*w)/(1-w^2)) + (1-z+z^2)*(1/(1-w^2)) =
      1 + (z-w)^2 / (1-w^2) := by
  field_simp
  ring

theorem separation {z w : ℝ} (hw : 0 < 1-w^2) (ne : z ≠ w) :
    1 < z*((1-2*w)/(1-w^2)) + (1-z+z^2)*(1/(1-w^2)) := by
  rw [parabola hw]
  have h := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) hw
  exact lt_add_of_pos_right _ h

/-- C and D are the proposed bundles. The hypotheses here are a list
of price, quantity and cost inequalities, independent of the coloring. -/
structure Market (R : V → V → Prop) where
  p : V → Bundle
  Cb : V → Bundle
  Db : V → Bundle
  p_nonneg : ∀ t i, 0 ≤ p t i
  c_nonneg : ∀ t i, 0 ≤ Cb t i
  d_nonneg : ∀ t i, 0 ≤ Db t i
  c4 : ∀ t, Cb t 3 = 0
  d2 : ∀ t, Db t 1 = 0
  d3 : ∀ t, Db t 2 = 0
  ownC : ∀ t, cost (p t) (Cb t) = 1
  ownD : ∀ t, cost (p t) (Db t) = 1
  cheap : ∀ s t, R s t → cost (p s) (Cb t) ≤ 0.041
  dear : ∀ s t, s ≠ t → ¬ R s t → 1 < cost (p s) (Cb t)
  separate : ∀ s t, s ≠ t → 1 < cost (p s) (Db t)
  first : ∀ s t, p s 0 * Db t 0 ≤ 0.002
  fourth : ∀ s t, p s 3 * (Db t 3 / 2) ≤ 0.51

abbrev Allocation (V : Type) := Bool → V → Bundle

def Feasible (M : Market R) (x : Allocation V) : Prop :=
  (∀ h t i, 0 ≤ x h t i) ∧
  (∀ t i, x false t i + x true t i = M.Cb t i + M.Db t i) ∧
  (∀ h t, cost (M.p t) (x h t) = 1)

def Weak (M : Market R) (x : Allocation V) (h : Bool) (s t : V) :=
  cost (M.p s) (x h t) ≤ 1

/-- No strict affordability edge can be followed by a return path. -/
def GARP (M : Market R) (x : Allocation V) :=
  ∀ h s t, cost (M.p s) (x h t) < 1 → ¬ Walk (Weak M x h) t s

def Acyclic (M : Market R) (x : Allocation V) :=
  ∀ h s, ¬ Walk (fun i j => Weak M x h i j ∧ i ≠ j) s s

def give (M : Market R) (c : V → Bool) : Allocation V :=
  fun h t => if c t = h then M.Cb t else M.Db t

theorem clear (M : Market R) (c : V → Bool) : Feasible M (give M c) := by
  refine ⟨?_,?_,?_⟩
  · intro h t i
    unfold give
    split
    · exact M.c_nonneg _ _
    · exact M.d_nonneg _ _
  · intro t i
    cases e : c t <;> simp [give,e,add_comm]
  · intro h t
    unfold give
    split
    · exact M.ownC _
    · exact M.ownD _

/-- D.7. Every nontrivial affordability edge ends at a date of the
consumer's own color. This also covers vertices with indegree zero. -/
theorem implement (M : Market R) {c : V → Bool} (hc : Valid R c) :
    Acyclic M (give M c) := by
  intro h s w
  let A := fun i j => Weak M (give M c) h i j ∧ i ≠ j
  have step (i j) (e : A i j) : R i j ∧ c j = h := by
    obtain ⟨le,ne⟩ := e
    unfold Weak give at le
    split at le
    · rename_i eq
      exact ⟨Classical.byContradiction (fun bad => not_le_of_gt (M.dear i j ne bad) le), eq⟩
    · exact False.elim (not_le_of_gt (M.separate i j ne) le)
  have path (i j) (p : Walk A i j) (hi : c i = h) : Walk (MonoEdge R c h) i j := by
    induction p with
    | one e => exact .one ⟨(step _ _ e).1, hi, (step _ _ e).2⟩
    | more e _ ih =>
      have f := step _ _ e
      exact .more ⟨f.1,hi,f.2⟩ (ih f.2)
  obtain ⟨t, ht⟩ := w.last
  exact hc h s (path s s w (step t s ht).2)

theorem acyclic_garp (M : Market R) {x : Allocation V} (feas : Feasible M x)
    (ac : Acyclic M x) : GARP M x := by
  intro h s t lt w
  have ne : s ≠ t := by
    intro eq
    subst t
    exact (ne_of_lt lt) (feas.2.2 h s)
  let A := fun i j => Weak M x h i j ∧ i ≠ j
  have shorten (a b) (p : Walk (Weak M x h) a b) : a = b ∨ Walk A a b := by
    induction p with
    | @one a b e =>
      by_cases eq : a = b
      · exact .inl eq
      · exact .inr (.one ⟨e,eq⟩)
    | @more a b d e _ ih =>
      by_cases eq : a = b
      · subst b; exact ih
      rcases ih with rfl | q
      · exact .inr (.one ⟨e,eq⟩)
      · exact .inr (.more ⟨e,eq⟩ q)
  exact ac h s (.more ⟨lt.le,ne⟩ ((shorten t s w).resolve_left ne.symm))


/-- D.8. A strict bound at every incoming edge for the person with
at most half of good 4. All coordinates may have been divided. -/
theorem cheap_share (M : Market R) {x : Allocation V} (feas : Feasible M x)
    {s t : V} (e : R s t) {h : Bool} (half : x h t 3 ≤ M.Db t 3 / 2) :
    cost (M.p s) (x h t) < 1 := by
  have cap (i) : x h t i ≤ M.Cb t i + M.Db t i := by
    rw [← feas.2.1]
    cases h
    · exact le_add_of_nonneg_right (feas.1 _ _ _)
    · exact le_add_of_nonneg_left (feas.1 _ _ _)
  have pay (i) := mul_le_mul_of_nonneg_left (cap i) (M.p_nonneg s i)
  have f := mul_le_mul_of_nonneg_left half (M.p_nonneg s 3)
  have h1 := pay 1
  have h2 := pay 2
  rw [M.d2,add_zero] at h1
  rw [M.d3,add_zero] at h2
  have hc := M.cheap s t e
  unfold cost at hc ⊢
  rw [M.c4,mul_zero] at hc
  linarith only [pay 0,h1,h2,f,hc,M.first s t,M.fourth s t]

theorem extract (M : Market R) {x : Allocation V} (feas : Feasible M x)
    (garp : GARP M x) : Colorable R := by
  let c := fun t => if x true t 3 ≤ M.Db t 3 / 2 then true else false
  have half (t) : x (c t) t 3 ≤ M.Db t 3 / 2 := by
    have e := feas.2.1 t 3
    rw [M.c4] at e
    unfold c
    split <;> linarith
  refine ⟨c,?_⟩
  intro h s w
  have strict (a b) (e : MonoEdge R c h a b) : cost (M.p a) (x h b) < 1 :=
    cheap_share M feas e.1 (by rw [← e.2.2]; exact half b)
  have back (a b) (p : Walk (MonoEdge R c h) a b) (eq : a = b) : False := by
    cases p with
    | one e => subst b; exact (strict _ _ e).ne (feas.2.2 _ _)
    | more e q => subst b; exact garp _ _ _ (strict _ _ e) (q.map (fun i j f => (strict _ _ f).le))
  exact back _ _ w rfl

/-- D.7–8. Exact equivalence at the allocation-and-revealed-preference
level, conditional on the constructed market satisfying its cost table. -/
theorem market_iff (M : Market R) :
    (∃ x, Feasible M x ∧ GARP M x) ↔ Colorable R := by
  constructor
  · rintro ⟨x,hx,hg⟩
    exact extract M hx hg
  · rintro ⟨c,hc⟩
    exact ⟨_,clear M c,acyclic_garp M (clear M c) (implement M hc)⟩

end D


/-! ## The clause selection arguments in Appendices E and J -/

namespace Selection

/-- A literal is a variable and the Boolean value that makes it true. -/
abbrev Clauses (X C : Type) := C → Finset (X × Bool)

def SAT (A : Clauses X C) :=
  ∃ v : X → Bool, ∀ i, ∃ l ∈ A i, v l.1 = l.2

def ThreeSAT (F : C → Pos → X × Bool) :=
  ∃ v : X → Bool, ∀ i, ∃ j, v (F i j).1 = (F i j).2

def fresh (X : Type) (i : C) (j : Pos) : (X ⊕ (C × Pos)) × Bool :=
  (.inr (i,j), true)

noncomputable def transform (F : C → Pos → X × Bool) :
    Clauses (X ⊕ (C × Pos)) (C ⊕ (C × Pos)) := by
  classical
  exact fun
    | .inl i => {fresh X i .a, fresh X i .b, fresh X i .c}
    | .inr (i,j) => {(.inr (i,j),false), (.inl (F i j).1,(F i j).2)}

theorem small (F : C → Pos → X × Bool) (i) : (transform F i).card ≤ 3 := by
  classical
  cases i with
  | inl i =>
    unfold transform
    exact le_trans (Finset.card_insert_le _ _)
      (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
  | inr d =>
    obtain ⟨i,j⟩ := d
    unfold transform
    exact le_trans (Finset.card_insert_le _ _) (by simp)

/-- The ternary and binary clauses together are equivalent to the
original instance, including repeated original literals. -/
theorem transform_iff (F : C → Pos → X × Bool) : SAT (transform F) ↔ ThreeSAT F := by
  classical
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨fun x => v (.inl x), ?_⟩
    intro i
    have read (j : Pos) (h : v (.inr (i,j)) = true) :
        ∃ j, v (.inl (F i j).1) = (F i j).2 := by
      obtain ⟨l,hl,e⟩ := hv (.inr (i,j))
      simp only [transform, Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · simp [h] at e
      · exact ⟨j,e⟩
    obtain ⟨l,hl,e⟩ := hv (.inl i)
    simp only [transform, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact read .a e
    · exact read .b e
    · exact read .c e
  · rintro ⟨v,hv⟩
    choose chosen works using hv
    let w : X ⊕ (C × Pos) → Bool := fun
      | .inl x => v x
      | .inr (i,j) => decide (chosen i = j)
    refine ⟨w,?_⟩
    rintro (i | ⟨i,j⟩)
    · refine ⟨fresh X i (chosen i), ?_, by simp [fresh,w]⟩
      cases h : chosen i <;> simp [transform]
    · by_cases eq : chosen i = j
      · subst j
        exact ⟨(.inl (F i (chosen i)).1,(F i (chosen i)).2), by simp [transform], works i⟩
      · exact ⟨(.inr (i,j),false), by simp [transform], by simp [w,eq]⟩

/-- A single common extraction argument. The thresholds are stated in
quantities for E and in deviations from the literal's base for J. -/
theorem extract (A : Clauses X C) (y : X × Bool → ℝ) (z : C → X × Bool → ℝ)
    (u v : ℝ)
    (large : ∀ i, (A i).card * v < ∑ l ∈ A i, z i l)
    (pair : ∀ i l, l ∈ A i → v < z i l → u < y l)
    (small : ∀ x, y (x,true) + y (x,false) ≤ 2*u) :
    SAT A := by
  let val : X → Bool := fun x => decide (u < y (x,true))
  refine ⟨val,?_⟩
  intro i
  have found : ∃ l ∈ A i, v < z i l := by
    by_contra! h
    apply not_le_of_gt (large i)
    calc
      _ ≤ ∑ _l ∈ A i, v := Finset.sum_le_sum h
      _ = _ := by simp
  obtain ⟨⟨x,b⟩,hl,high⟩ := found
  have hy := pair i _ hl high
  refine ⟨(x,b),hl,?_⟩
  cases b
  · have le : y (x,true) ≤ u := by linarith [small x]
    simp [val,not_lt.mpr le]
  · simp [val,hy]

/-- E.1. The residual clause supply, the variable supply and the pairwise
GARP implication suffice to recover an assignment. -/
theorem general (A : Clauses X C) (y : X × Bool → ℝ) (z κ : C → X × Bool → ℝ)
    (size : ∀ i, (A i).card ≤ 3)
    (sup : ∀ i, 4 - 0.505 ≤ ∑ l ∈ A i, z i l)
    (var : ∀ x, y (x,true) + y (x,false) ≤ 1.5)
    (band : ∀ i l, l ∈ A i → 0.99 < κ i l ∧ κ i l < 1.01)
    (garp : ∀ i l, l ∈ A i → κ i l < z i l → κ i l < y l) :
    SAT A := by
  apply extract A y z 0.99 1.05
  · intro i
    have le : ((A i).card : ℝ) ≤ 3 := by exact_mod_cast size i
    linarith [sup i]
  · intro i l hl hz
    obtain ⟨lo,hi⟩ := band i l hl
    exact lt_trans lo (garp i l hl (by linarith))
  · intro x
    linarith [var x]

/-- J.1. Works with extra consumers, since the clause excess is still
positive and the sum of deviations is negative at every variable date. -/
theorem additive (A : Clauses X C) (y : X × Bool → ℝ) (z : C → X × Bool → ℝ)
    (sup : ∀ i, 0 < ∑ l ∈ A i, z i l)
    (var : ∀ x, y (x,true) + y (x,false) ≤ 0)
    (garp : ∀ i l, l ∈ A i → 0 < z i l → 0 < y l) :
    SAT A :=
  extract A y z 0 0 (by simpa using sup) garp (by simpa using var)

end Selection


/-! ## Exact three-state economy for the two-person case of Appendix N

To verify the finite slope test we can use just two bonus values. This
permits ties. The extra perturbation for differentiability is separate.
The common probability factor is absorbed in the multipliers.
-/

namespace N
noncomputable section

open Node Equilibrium.CommonBeliefs
variable {F : C → Pos → X}

inductive Group (X C : Type) where
  | g (x : X)
  | e (x : X)
  | u (i : C) (j : Pos)
  | spare (x : X)

def group (F : C → Pos → X) : Node X C → Pos → Group X C
  | anchor x, .a => .g x
  | anchor x, .b => .e x
  | anchor x, .c => .spare x
  | partner i j, .a => .e (F i j)
  | partner i j, .b => .g (F i j)
  | partner i j, .c => .u i j
  | occ i j, .a => .u i j
  | occ i j, .b => .e (F i j)
  | occ i j, .c => .u i j.next

theorem target_of_edge {s t} (e : Edge F s t) :
    ∃ j, j ≠ Pos.a ∧ group F s j = group F t .a := by
  cases e with
  | anchorOut i j => exact ⟨.b,by decide,rfl⟩
  | partnerIn i j => exact ⟨.b,by decide,rfl⟩
  | partnerOut i j => exact ⟨.c,by decide,rfl⟩
  | occOut i j k l same => exact ⟨.b,by decide,by simp [group,same]⟩
  | clause i j => exact ⟨.c,by decide,rfl⟩

theorem edge_of_target {s t j} (hj : j ≠ Pos.a) (eq : group F s j = group F t .a) :
    Edge F s t := by
  cases s <;> cases t <;> cases j <;> simp [group] at hj eq
  · rw [eq]; exact .anchorOut _ _
  · rw [← eq]; exact .partnerIn _ _
  · obtain ⟨rfl,rfl⟩ := eq; exact .partnerOut _ _
  · exact .occOut _ _ _ _ eq
  · obtain ⟨rfl,rfl⟩ := eq; exact .clause _ _

def grade (F : C → Pos → X) (v : X → Bool) : Node X C → ℝ := by
  classical
  exact fun t => if ∃ s, Edge F s t ∧ paint F v s = paint F v t then 0.3 else 0.1

def d (F : C → Pos → X) (v : X → Bool) (h : Bool) (t : Node X C) : ℝ :=
  if paint F v t = h then grade F v t else -(grade F v t)

theorem grade_range (v : X → Bool) (t) :
    0.1 ≤ grade F v t ∧ grade F v t ≤ 0.3 := by
  unfold grade
  split <;> norm_num

theorem grade_edge {v : X → Bool} (hv : Satisfies F v) {s t} (e : Edge F s t)
    (eq : paint F v s = paint F v t) :
    grade F v s = 0.1 ∧ grade F v t = 0.3 := by
  classical
  have clause_only : ∀ a b, Edge F a b → paint F v a = paint F v b →
      ∃ i j, a = occ i j ∧ b = occ i j.next := by
    intro a b f he
    cases f with
    | clause i j => exact ⟨i,j,rfl,rfl⟩
    | occOut i j k l same => simp [paint, same] at he
    | _ => simp [paint] at he
  have no : ¬ ∃ x, Edge F x s ∧ paint F v x = paint F v s := by
    rintro ⟨x,es,ex⟩
    obtain ⟨i,j,rfl,rfl⟩ := clause_only x s es ex
    obtain ⟨k,l,he,rfl⟩ := clause_only _ t e eq
    obtain ⟨rfl,rfl⟩ := Node.occ.inj he
    apply hv i
    cases j <;> simp only [Pos.next,paint] at ex eq <;> constructor <;> first
      | exact ex
      | exact eq
      | exact (ex.trans eq).symm
  exact ⟨if_neg no, if_pos ⟨s,e,eq⟩⟩

theorem d_edge {v : X → Bool} (hv : Satisfies F v) {s t} (e : Edge F s t) (h : Bool) :
    (0 < d F v h t ∧ d F v h s + 0.05 < d F v h t) ∨
    (d F v h t < 0 ∧ d F v h t + 0.05 < d F v h s) := by
  have hs := grade_range (F := F) v s
  have ht := grade_range (F := F) v t
  unfold d
  by_cases eq : paint F v s = paint F v t
  · obtain ⟨es,et⟩ := grade_edge hv e eq
    rw [eq,es,et]
    split <;> norm_num
  · by_cases he : paint F v t = h
    · rw [if_pos he, if_neg (fun f => eq (f.trans he.symm))]
      left; constructor <;> linarith
    · have he' : paint F v s = h := bool_link eq he
      rw [if_neg he, if_pos he']
      right; constructor <;> linarith

theorem d_own {v : X → Bool} {s t} (eq : group F s .a = group F t .a) (h : Bool) :
    (0 < d F v h t ↔ 0 < d F v h s) := by
  have same : paint F v s = paint F v t := by
    cases s <;> cases t <;> simp [group] at eq <;> simp [paint,eq]
  have hs := grade_range (F := F) v s
  have ht := grade_range (F := F) v t
  unfold d
  rw [same]
  split <;> constructor <;> intro <;> linarith

theorem d_range {v : X → Bool} {h t} : -0.3 ≤ d F v h t ∧ d F v h t ≤ 0.3 := by
  have ht := grade_range (F := F) v t
  unfold d
  split <;> constructor <;> linarith


def amount (i : Pos) (u : ℝ) : ℝ :=
  if i = .a then (if 0 < u then 12 else 1) + u else 2 + u

def premium (i : Pos) : ℝ := if i = .a then 1.01 else 1

def slope (i : Pos) (u : ℝ) : ℝ := (1-u) * premium i

theorem limits (i : Pos) {u : ℝ} (hu : -0.3 ≤ u ∧ u ≤ 0.3) :
    (0.65 ≤ amount i u ∧ amount i u ≤ 13) ∧ (0.65 ≤ slope i u ∧ slope i u ≤ 1.37) := by
  unfold amount slope premium
  split_ifs <;> constructor <;> constructor <;> linarith

theorem own_target {u w : ℝ} {j : Pos} (hj : j ≠ .a)
    (hu : -0.3 ≤ u ∧ u ≤ 0.3) (hw : -0.3 ≤ w ∧ w ≤ 0.3)
    (gap : (0 < u ∧ w + 0.05 < u) ∨ (u < 0 ∧ u + 0.05 < w)) :
    (amount .a u < amount j w ∧ slope j w < slope .a u) ∨
    (amount j w < amount .a u ∧ slope .a u < slope j w) := by
  simp only [amount, slope, premium, if_true, if_pos rfl, if_neg hj]
  rcases gap with ⟨hp,hq⟩ | ⟨hp,hq⟩
  · rw [if_pos hp]
    right; constructor <;> linarith
  · rw [if_neg (not_lt.mpr hp.le)]
    left; constructor <;> linarith

theorem same_group {v : X → Bool} (hv : Satisfies F v) {s t : Node X C} {i j : Pos}
    (eq : group F t i = group F s j) (h : Bool)
    (gt : amount j (d F v h s) < amount i (d F v h t)) :
    slope i (d F v h t) < slope j (d F v h s) := by
  by_cases hi : i = .a
  · subst i
    by_cases hj : j = .a
    · subst j
      have hh := d_own (v := v) eq h
      simp only [amount, slope, premium, if_true, if_pos rfl, hh] at gt ⊢
      split at gt <;> linarith
    have e := edge_of_target hj eq.symm
    rcases own_target hj d_range d_range (d_edge hv e h) with f|f
    · exact False.elim (lt_asymm gt f.1)
    · exact f.2
  by_cases hj : j = .a
  · subst j
    have e := edge_of_target hi eq
    rcases own_target hi d_range d_range (d_edge hv e h) with f|f
    · exact f.2
    · exact False.elim (lt_asymm gt f.1)
  simp only [amount, slope, premium, if_neg hi, if_neg hj] at gt ⊢
  linarith


abbrev Scale (X C : Type) := Group X C → ℝ

def price (F : C → Pos → X) (P : Scale X C) (t : Node X C) (i : Pos) :=
  premium i * P (group F t i)

def supply (F : C → Pos → X) (P : Scale X C) (t : Node X C) (i : Pos) :=
  (if i = .a then 13 else 4) / P (group F t i)

def share (F : C → Pos → X) (P : Scale X C) (v : X → Bool) (h : Bool)
    (t : Node X C) (i : Pos) :=
  amount i (d F v h t) / P (group F t i)

def Separated (P : Scale X C) : Prop :=
  ∀ g k, g ≠ k → 200*P g ≤ P k ∨ 200*P k ≤ P g

theorem different {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (e : 200*p ≤ q)
    {i j : Pos} {u w : ℝ} (hu : -0.3 ≤ u ∧ u ≤ 0.3) (hw : -0.3 ≤ w ∧ w ≤ 0.3) :
    amount j w / q < amount i u / p ∧ slope i u * p < slope j w * q := by
  obtain ⟨⟨a,_⟩,⟨_,b⟩⟩ := limits i hu
  obtain ⟨⟨_,c⟩,⟨d,_⟩⟩ := limits j hw
  constructor
  · rw [div_lt_div_iff₀ hq hp]
    linarith [mul_le_mul_of_nonneg_right a hq.le, mul_le_mul_of_nonneg_right c hp.le]
  · linarith [mul_le_mul_of_nonneg_right b hp.le, mul_le_mul_of_nonneg_right d hq.le]

private theorem bool_sum (f : Bool → ℝ) : ∑ h, f h = f true + f false := by
  rw [show (Finset.univ : Finset Bool) = {true,false} by decide]
  simp

theorem clears (P : Scale X C) (v : X → Bool) (t : Node X C) (i : Pos) :
    ∑ h : Bool, share F P v h t i = supply F P t i := by
  have g := grade_range (F := F) v t
  have hg : 0 < grade F v t := by linarith
  have ng : ¬ 0 < - grade F v t := by linarith
  rw [bool_sum]
  unfold share supply
  rw [← add_div]
  congr 1
  cases h : paint F v t <;> by_cases hi : i = .a <;>
    simp [amount,d,h,hg,ng,hi] <;> linarith


theorem supported {P : Scale X C} (hp : ∀ g, 0 < P g) (sep : Separated P)
    {v : X → Bool} (hv : Satisfies F v) (h : Bool) :
    Supported (price F P) (share F P v h) := by
  refine ⟨fun t => 1-d F v h t, ?_, ?_⟩
  · intro t
    change 0 < 1 - d F v h t
    linarith [(d_range (F := F) (v := v) (h := h) (t := t)).2]
  · intro t i s j gt
    unfold share at gt
    unfold price
    rw [← mul_assoc, ← mul_assoc]
    change slope i (d F v h t) * P (group F t i) < slope j (d F v h s) * P (group F s j)
    by_cases eq : group F t i = group F s j
    · rw [eq] at gt ⊢
      exact mul_lt_mul_of_pos_right (same_group hv eq h
        ((div_lt_div_iff_of_pos_right (hp _)).mp gt)) (hp _)
    rcases sep _ _ eq with lt | lt
    · exact (different (hp _) (hp _) lt d_range d_range).2
    · have hlt : amount i (d F v h t) / P (group F t i) <
          amount j (d F v h s) / P (group F s j) :=
        (different (hp _) (hp _) lt d_range d_range).1
      exact False.elim (lt_asymm gt hlt)

theorem realize {P : Scale X C} (hp : ∀ g, 0 < P g) (sep : Separated P)
    {v : X → Bool} (hv : Satisfies F v) :
    Feasible Bool (price F P) (supply F P) := by
  refine ⟨share F P v, ?_, clears P v, supported hp sep hv⟩
  intro h t i
  apply div_nonneg _ (hp _).le
  have b := (limits i (d_range (F := F) (v := v) (h := h) (t := t))).1.1
  linarith

theorem recover {P : Scale X C} (hp : ∀ g, 0 < P g)
    (feas : Feasible Bool (price F P) (supply F P)) : Satisfiable F := by
  obtain ⟨x,positive,clear,hs⟩ := feas
  unfold Supported at hs
  choose μ hm rule using hs
  let c := fun t => if x true t .a < x false t .a then false else true
  apply (graph_iff F).mp
  refine ⟨c, valid_of_drop c μ ?_⟩
  intro s t e
  obtain ⟨j,hj,hg⟩ := target_of_edge e
  have a := clear t .a
  have b := clear s j
  rw [bool_sum] at a b
  simp only [supply,hg,if_neg hj,if_true] at a b
  have lower : x true t .a + x false t .a ≤ 2*x (c t) t .a := by
    unfold c
    split <;> linarith
  have upper : x (c t) s j ≤ x true s j + x false s j := by
    cases c t
    · exact le_add_of_nonneg_left (positive _ _ _)
    · exact le_add_of_nonneg_right (positive _ _ _)
  have size : 2 * (4/P (group F t .a)) < 13/P (group F t .a) := by
    rw [← mul_div_assoc, div_lt_div_iff_of_pos_right (hp _)]
    norm_num
  have gt : x (c t) s j < x (c t) t .a := by linarith
  have less := rule (c t) t .a s j gt
  simp only [price, premium, if_neg hj, if_true, one_mul,hg] at less
  apply fall_of_premium (hp (group F t .a)) (show (0:ℝ) < 0.01 by norm_num) (hm _ _)
  convert less.le using 2
  norm_num

/-- Claims N.1–3 composed. The full finite marginal test with two consumers,
all three states, market clearing, and endogenous incomes. -/
theorem economy_iff {P : Scale X C} (hp : ∀ g, 0 < P g) (sep : Separated P) :
    Feasible Bool (price F P) (supply F P) ↔ Satisfiable F := by
  constructor
  · exact recover hp
  · rintro ⟨v,hv⟩
    exact realize hp sep hv

end
end N


/-! ## From signed 3-SAT to three states via monotone NAE -/

namespace Reduction

open Selection
/-- Each original variable and each fresh variable gets both sign copies.
The shared Boolean is represented by none. -/
abbrev Atom (X C : Type) := Option (X ⊕ C)
abbrev Copy (X C : Type) := Atom X C × Bool
abbrev Row (X C : Type) := (C × Bool) ⊕ Atom X C

def literal (F : C → Pos → X × Bool) (i : C) (j : Pos) : Copy X C :=
  (some (.inl (F i j).1), (F i j).2)

def mono (F : C → Pos → X × Bool) : Row X C → Pos → Copy X C
  | .inl (i,false), .a => literal F i .a
  | .inl (i,false), .b => literal F i .b
  | .inl (i,false), .c => (some (.inr i), true)
  | .inl (i,true), .a => (some (.inr i), false)
  | .inl (i,true), .b => literal F i .c
  | .inl (_,true), .c => (none,true)
  | .inr x, .a => (x,true)
  | .inr x, .b => (x,false)
  | .inr x, .c => (x,false)

def encode (v : X → Bool) (z : C → Bool) : Copy X C → Bool
  | (none,b) => !b
  | (some (.inl x),b) => decide (v x = b)
  | (some (.inr i),b) => decide (z i = b)

theorem as_or {F : C → Pos → X × Bool} {v : X → Bool} (i : C) :
    (∃ j, v (F i j).1 = (F i j).2) ↔
      (decide (v (F i .a).1 = (F i .a).2) = true ∨
       decide (v (F i .b).1 = (F i .b).2) = true ∨
       decide (v (F i .c).1 = (F i .c).2) = true) := by
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨j,h⟩
    cases j
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · rintro (a | b | c)
    · exact ⟨.a,a⟩
    · exact ⟨.b,b⟩
    · exact ⟨.c,c⟩


theorem to_mono {F : C → Pos → X × Bool} (h : ThreeSAT F) :
    Satisfiable (mono F) := by
  obtain ⟨v,hv⟩ := h
  have split (i : C) := (clause_split _ _ _).mp ((as_or (F := F) (v := v) i).mp (hv i))
  choose z hz using split
  refine ⟨encode v z,?_⟩
  rintro (⟨i,b⟩|x)
  · have yes : decide (z i = true) = z i := by cases z i <;> rfl
    have no : decide (z i = false) = (!z i) := by cases z i <;> rfl
    cases b
    · simp only [mono,literal,encode,yes]
      exact (hz i).1
    · simp only [mono,literal,encode,no]
      exact (hz i).2
  · simp only [mono,sign_pair]
    rcases x with _|x
    · rfl
    · cases x with
      | inl a => simp only [encode]; cases v a <;> rfl
      | inr i => simp only [encode]; cases z i <;> rfl

theorem normalized {F : C → Pos → X × Bool} (h : Satisfiable (mono F)) :
    ∃ c, Satisfies (mono F) c ∧ c (none,true) = false := by
  obtain ⟨c,hc⟩ := h
  cases he : c (none,true) with
  | false => exact ⟨c,hc,he⟩
  | true =>
    refine ⟨fun x => !(c x),fun i => (flip_invariant _ _ _).mpr (hc i),?_⟩
    simp [he]

theorem of_mono {F : C → Pos → X × Bool} (h : Satisfiable (mono F)) :
    ThreeSAT F := by
  obtain ⟨c,hc,zero⟩ := normalized h
  have opp (x : Atom X C) : c (x,false) = !(c (x,true)) :=
    (sign_pair _ _).mp (hc (.inr x))
  let v : X → Bool := fun x => c (some (.inl x),true)
  have read (i j) : c (literal F i j) = decide (v (F i j).1 = (F i j).2) := by
    unfold literal v
    cases (F i j).2
    · rw [opp]
      cases c (some (.inl (F i j).1),true) <;> rfl
    · cases c (some (.inl (F i j).1),true) <;> rfl
  refine ⟨v,?_⟩
  intro i
  have a := hc (.inl (i,false))
  have b := hc (.inl (i,true))
  simp only [mono, read] at a
  simp only [mono, opp, read, zero] at b
  exact (as_or (F := F) (v := v) i).mpr ((clause_split _ _ _).mpr ⟨_,a,b⟩)

theorem monotone_iff (F : C → Pos → X × Bool) :
    Satisfiable (mono F) ↔ ThreeSAT F := ⟨of_mono,to_mono⟩

/-- Composition with the three-good graph in K. -/
theorem three_good_graph (F : C → Pos → X × Bool) :
    Colorable (K.Edge (mono F)) ↔ ThreeSAT F :=
  (K.graph_iff _).trans (monotone_iff _)


/-- The exponentially separated bases of Appendix N, for any injective
numbering of the groups and spares. -/
noncomputable def scale {A B : Type} (r : N.Group A B → ℕ) : N.Scale A B :=
  fun g => 200 ^ r g

theorem separated {A B : Type} {r : N.Group A B → ℕ} (inj : Function.Injective r) :
    N.Separated (scale r) := by
  have step {a b} (lt : r a < r b) : 200 * scale r a ≤ scale r b := by
    unfold scale
    rw [mul_comm, ← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt lt)
  intro g k ne
  rcases Nat.lt_or_gt_of_ne (show r g ≠ r k from fun e => ne (inj e)) with h | h
  · exact .inl (step h)
  · exact .inr (step h)

/-- The logical reduction from arbitrary signed 3-SAT to (7), with
two people, three states, unobserved incomes, and the explicit market
data of Appendix N. This is a feasibility equivalence. Encoding length,
running time, and smoothing of the outcome are separate questions. -/
theorem three_states (F : C → Pos → X × Bool)
    (r : N.Group (Copy X C) (Row X C) → ℕ) (inj : Function.Injective r) :
    CommonBeliefs.Feasible Bool (N.price (mono F) (scale r)) (N.supply (mono F) (scale r))
      ↔ ThreeSAT F :=
  (N.economy_iff (fun _ => pow_pos (by norm_num) _) (separated inj)).trans (monotone_iff _)


open CommonBeliefs

instance : Fintype Pos where
  elems := {.a,.b,.c}
  complete := by intro i; cases i <;> simp

noncomputable instance nodeFintype [Fintype X] [Fintype C] : Fintype (N.Node X C) := by
  let f : X ⊕ ((C × Pos) × Bool) → N.Node X C := fun
    | .inl x => .anchor x
    | .inr ((i,j),false) => .occ i j
    | .inr ((i,j),true) => .partner i j
  classical
  apply Fintype.ofSurjective f
  intro t
  cases t with
  | anchor x => exact ⟨.inl x,rfl⟩
  | occ i j => exact ⟨.inr ((i,j),false),rfl⟩
  | partner i j => exact ⟨.inr ((i,j),true),rfl⟩

noncomputable instance groupFintype [Fintype X] [Fintype C] : Fintype (N.Group X C) := by
  let f : (X × Pos) ⊕ (C × Pos) → N.Group X C := fun
    | .inl (x,.a) => .g x
    | .inl (x,.b) => .e x
    | .inl (x,.c) => .spare x
    | .inr (i,j) => .u i j
  classical
  apply Fintype.ofSurjective f
  intro t
  cases t with
  | g x => exact ⟨.inl (x,.a),rfl⟩
  | e x => exact ⟨.inl (x,.b),rfl⟩
  | spare x => exact ⟨.inl (x,.c),rfl⟩
  | u i j => exact ⟨.inr (i,j),rfl⟩

/-- Uniform beliefs. The factor of 1/3 on actual prices preserves all
budgets and makes the adjusted prices precisely the constructed prices. -/
theorem three_states_eu [Fintype X] [Fintype C] (F : C → Pos → X × Bool)
    (r : N.Group (Copy X C) (Row X C) → ℕ) (inj : Function.Injective r) :
    Rational Bool (fun t i => N.price (mono F) (scale r) t i / 3)
      (fun _ => 1/3) (N.supply (mono F) (scale r)) ↔ ThreeSAT F := by
  have hp (t i) : 0 < N.price (mono F) (scale r) t i / 3 := by
    unfold N.price N.premium scale
    split <;> positivity
  rw [rational_iff hp (fun _ => by norm_num)]
  have he : adjusted (fun t i => N.price (mono F) (scale r) t i / 3)
      (fun _ => 1/3) = N.price (mono F) (scale r) := by
    funext t i
    unfold adjusted
    ring
  rw [he]
  exact three_states F r inj


/-- Index the powers by consecutive natural numbers. Order within the
groups is immaterial for two consumers. -/
noncomputable def rank (X C : Type) [Fintype X] [Fintype C]
    (g : N.Group (Copy X C) (Row X C)) : ℕ :=
  (Fintype.equivFin _ g).val + 1

theorem rank_injective [Fintype X] [Fintype C] : Function.Injective (rank X C) := by
  intro a b eq
  apply (Fintype.equivFin _).injective
  apply Fin.ext
  exact Nat.succ.inj eq

theorem rank_bound [Fintype X] [Fintype C] (g : N.Group (Copy X C) (Row X C)) :
    rank X C g ≤ Fintype.card (N.Group (Copy X C) (Row X C)) :=
  (Fintype.equivFin _ g).isLt

/-- Two consumers and three states, from a finite signed instance alone. -/
theorem signed_to_eu [Fintype X] [Fintype C] (F : C → Pos → X × Bool) :
    Rational Bool (fun t i => N.price (mono F) (scale (rank X C)) t i / 3)
      (fun _ => 1/3) (N.supply (mono F) (scale (rank X C))) ↔ ThreeSAT F :=
  three_states_eu F _ rank_injective


theorem pos_card : Fintype.card Pos = 3 := by decide

theorem dates_size [Fintype X] [Fintype C] :
    Fintype.card (N.Node X C) ≤ Fintype.card (X ⊕ ((C × Pos) × Bool)) := by
  let f : X ⊕ ((C × Pos) × Bool) → N.Node X C := fun
    | .inl x => .anchor x
    | .inr ((i,j),false) => .occ i j
    | .inr ((i,j),true) => .partner i j
  apply Fintype.card_le_of_surjective f
  intro t
  cases t with
  | anchor x => exact ⟨.inl x,rfl⟩
  | occ i j => exact ⟨.inr ((i,j),false),rfl⟩
  | partner i j => exact ⟨.inr ((i,j),true),rfl⟩

theorem groups_size [Fintype X] [Fintype C] :
    Fintype.card (N.Group X C) ≤ Fintype.card ((X × Pos) ⊕ (C × Pos)) := by
  let f : (X × Pos) ⊕ (C × Pos) → N.Group X C := fun
    | .inl (x,.a) => .g x
    | .inl (x,.b) => .e x
    | .inl (x,.c) => .spare x
    | .inr (i,j) => .u i j
  apply Fintype.card_le_of_surjective f
  intro t
  cases t with
  | g x => exact ⟨.inl (x,.a),rfl⟩
  | e x => exact ⟨.inl (x,.b),rfl⟩
  | spare x => exact ⟨.inl (x,.c),rfl⟩
  | u i j => exact ⟨.inr (i,j),rfl⟩


/-- Linear bounds on the number of dates and largest exponent, including
the private variables and opposite-sign constraints in the transformation. -/
theorem linear_size [Fintype X] [Fintype C] :
    Fintype.card (N.Node (Copy X C) (Row X C)) ≤ 8*Fintype.card X + 20*Fintype.card C + 8 ∧
    ∀ g, rank X C g ≤ 9*Fintype.card X + 15*Fintype.card C + 9 := by
  constructor
  · apply le_trans dates_size
    simp [Copy,Row,Atom,Fintype.card_sum,Fintype.card_prod,pos_card]
    omega
  · intro g
    apply le_trans ((rank_bound g).trans groups_size)
    simp [Copy,Row,Atom,Fintype.card_sum,Fintype.card_prod,pos_card]
    omega

/-- Rational input data with explicit bounds on *both* integers. -/
def Bounded (n : ℕ) (x : ℝ) : Prop :=
  ∃ a b : ℕ, a ≤ 300 * 200^n ∧ b ≤ 300 * 200^n ∧ 0 < b ∧ x = (a : ℝ) / b

theorem data_bound [Fintype X] [Fintype C] (F : C → Pos → X × Bool)
    (t : N.Node (Copy X C) (Row X C)) (i : Pos) :
    let n := 9*Fintype.card X + 15*Fintype.card C + 9
    Bounded n (N.price (mono F) (scale (rank X C)) t i / 3) ∧
    Bounded n (N.supply (mono F) (scale (rank X C)) t i) := by
  let g := N.group (mono F) t i
  let m := rank X C g
  let n := 9*Fintype.card X + 15*Fintype.card C + 9
  have le : m ≤ n := (linear_size (X := X) (C := C)).2 g
  have big : 200^m ≤ (200:ℕ)^n := Nat.pow_le_pow_right (by decide) le
  have hb : 1 ≤ (200:ℕ)^m := Nat.one_le_pow m 200 (by decide)
  change Bounded n (N.premium i * (200:ℝ)^m / 3) ∧
    Bounded n ((if i = .a then 13 else 4) / (200:ℝ)^m)
  constructor
  · unfold N.premium
    split
    · refine ⟨101*200^m,300,by omega,by omega,by decide,?_⟩
      push_cast
      ring
    · refine ⟨100*200^m,300,by omega,by omega,by decide,?_⟩
      push_cast
      ring
  · split
    · refine ⟨13,200^m,by omega,by omega,by omega,?_⟩
      push_cast
      rfl
    · refine ⟨4,200^m,by omega,by omega,by omega,?_⟩
      push_cast
      rfl

end Reduction

namespace N

theorem distinct (F : C → Pos → X) (t : Node X C) : Function.Injective (group F t) := by
  intro i j e
  cases t <;> cases i <;> cases j <;> simp [group] at e ⊢
  all_goals rename_i k l; cases l <;> simp [Pos.next] at e

theorem direction {F : C → Pos → X} {P : Scale X C} (hp : ∀ g, 0 < P g)
    {t : Node X C} {i j : Pos} (le : 200 * P (group F t i) ≤ P (group F t j)) :
    price F P t i < price F P t j ∧ supply F P t j < supply F P t i := by
  constructor
  · unfold price premium
    split_ifs <;> linarith [hp (group F t i)]
  · unfold supply
    rw [div_lt_div_iff₀ (hp _) (hp _)]
    split_ifs <;> linarith [hp (group F t i)]

/-- The order restriction is strict even on instances that fail the
multi-date test. The construction never relies on zero supplies. -/
theorem strict_order (F : C → Pos → X) {P : Scale X C} (hp : ∀ g, 0 < P g)
    (sep : Separated P) (t : Node X C) (i j : Pos) (ne : i ≠ j) :
    0 < price F P t i ∧ 0 < supply F P t i ∧
    ((price F P t i < price F P t j ∧ supply F P t j < supply F P t i) ∨
     (price F P t j < price F P t i ∧ supply F P t i < supply F P t j)) := by
  have pos := hp (group F t i)
  refine ⟨?_,?_,?_⟩
  · unfold price premium; split <;> positivity
  · unfold supply; split <;> positivity
  rcases sep _ _ (fun h => ne (distinct F t h)) with a|b
  · exact .inl (direction hp a)
  · exact .inr (direction hp b)

end N

namespace D

/-! ## Price estimates for the three ranking coordinates -/

noncomputable def contribution (a : ℝ) (r m : ℕ) : ℝ := a * 1000^r / 1000^m

theorem below {a b : ℝ} {r m : ℕ} (ha : 0 ≤ a) (hb : a ≤ b) (h : r ≤ m) :
    contribution a r m ≤ b := by
  unfold contribution
  rw [div_le_iff₀ (by positivity)]
  exact mul_le_mul hb (pow_le_pow_right₀ (by norm_num) h) (by positivity) (ha.trans hb)

/-- D.5 when all three coordinates meet their cutoffs. The distinguished
coordinate is listed first and differs strictly from its cutoff. -/
theorem cheap_three {a b c : ℝ} {r s t l m n : ℕ}
    (ua : a ≤ 1) (hb : 0 ≤ b) (ub : b ≤ 0.02)
    (hc : 0 ≤ c) (uc : c ≤ 0.02) (h : r < l) (k : s ≤ m) (q : t ≤ n) :
    contribution a r l + contribution b s m + contribution c t n ≤ 0.041 := by
  have ranked : (1000:ℝ)^r * 1000 ≤ (1000:ℝ)^l := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) h
  have low : contribution a r l ≤ 0.001 := by
    unfold contribution
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right ua (show 0 ≤ (1000:ℝ)^r by positivity)]
  linarith [below hb ub k, below hc uc q]

/-- D.5 when one coordinate exceeds the corresponding cutoff. -/
theorem dear_one {a : ℝ} {r m : ℕ} (ha : 0.01 ≤ a) (h : m < r) :
    10 ≤ contribution a r m := by
  unfold contribution
  rw [le_div_iff₀ (by positivity)]
  have ranked : (1000:ℝ)^m * 1000 ≤ (1000:ℝ)^r := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) h
  linarith [mul_le_mul_of_nonneg_right ha (show 0 ≤ (1000:ℝ)^r by positivity)]

/-- D.8. The price and quantity estimates for the separating bundle. -/
theorem separating_bounds {z w : ℝ} (hz : 0 < z) (uz : z ≤ 0.001)
    (hw : 0 < w) (uw : w ≤ 0.001) :
    z * ((1-2*w)/(1-w^2)) ≤ 0.002 ∧
    (1-z+z^2) * ((1/(1-w^2))/2) ≤ 0.51 := by
  have wz : w^2 ≤ 0.000001 := by nlinarith
  have den : 0 < 1-w^2 := by linarith
  constructor
  · rw [← mul_div_assoc,div_le_iff₀ den]
    nlinarith [mul_pos hz hw]
  · rw [div_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith

end D
end Equilibrium.Reductions

